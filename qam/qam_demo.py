"""
Quantum Analogical Modeling (QAM) — essential / pedagogical reference
=====================================================================

A small, runnable Qiskit circuit that reproduces the *prediction distribution*
of Analogical Modeling (AM) by exploiting the three quantum ideas from
R. Skousen, "Quantum Analogical Modeling with Homogeneous Pointers" (2010):

  1. SUPERPOSITION OVER SUPRACONTEXTS.  n Hadamards put the n "context-label"
     qubits into a uniform superposition of all 2^n supracontexts at once.
     Everything below is applied once, to the whole superposition — this is the
     "lattice filling in parallel" that classically costs O(2^n).

  2. A HOMOGENEITY ORACLE that drives heterogeneous supracontexts to amplitude
     zero (here: a controlled rotation that leaves the "keep" ancilla at |0>
     for any supracontext that is not homogeneous, so it is discarded).

  3. THE BORN RULE gives AM's squared-count rule *for free*: we prepare the
     amplitude of a homogeneous supracontext proportional to its size s, so the
     measurement probability is proportional to s^2 — exactly AM's quadratic
     pointer rule (Skousen's Q = 1 - sum p_i^2 "parallels the squaring of the
     amplitude in quantum mechanics").

The final measurement SAMPLES a predicted outcome with AM's probabilities.

Relation to the #P-hardness proof in this repository
----------------------------------------------------
The Lean proof shows that computing the EXACT AM score is #P-hard.  This does
not contradict QAM: QAM *samples* a prediction, it does not compute the exact
score.  Sampling is strictly weaker than exact counting (quantum machines
routinely sample from distributions whose exact probabilities are #P-hard).
Reading the exact counts back out of this circuit would still need exponentially
many measurements — that is where the #P-hardness reasserts itself.

Scope / honest simplifications (see README.md)
----------------------------------------------
* "Homogeneous" here means DETERMINISTIC: a supracontext is kept iff it is
  non-empty and all its exemplars share one outcome.  (Full AM homogeneity is
  the weaker "no heterogeneous pointer" condition; the deterministic case is a
  clean, faithful special case that both the classical and quantum sides use
  identically, so a match is meaningful.)
* The oracle (which supracontexts are homogeneous, their size and outcome) is
  precomputed classically to keep the circuit readable.  A *scalable* QAM
  computes homogeneity reversibly in-circuit from the data (Skousen's
  V^2/W^2/P^2/H^2 arrays); that is what makes the superposition do the 2^n work.
"""

from __future__ import annotations

import math
from collections import defaultdict
from itertools import combinations

from qiskit import QuantumCircuit
from qiskit.circuit.library import RYGate
from qiskit.quantum_info import Statevector


# ---------------------------------------------------------------------------
# Toy dataset (Skousen-style).  Binary features; two outcomes "A" and "B".
# With this data the classical AM prediction is A : B = 6 : 1.
# ---------------------------------------------------------------------------
TEST = (1, 1, 1)
DATA = [
    ((1, 1, 0), "A"),
    ((1, 0, 1), "A"),
    ((0, 1, 1), "B"),
    ((0, 0, 1), "B"),
]


# ---------------------------------------------------------------------------
# Classical Analogical Modeling (the ground-truth baseline)
# ---------------------------------------------------------------------------
def _agreement(exemplar, test):
    """Feature indices on which `exemplar` agrees with `test`."""
    return frozenset(i for i, (e, t) in enumerate(zip(exemplar, test)) if e == t)


def supracontexts(test, data):
    """
    Map each supracontext G (a subset of feature indices) to the list of
    outcomes of its members.  An exemplar is a member of G iff it agrees with
    `test` on every feature in G (i.e. G is a subset of its agreement set).
    """
    n = len(test)
    ag = [(_agreement(x, test), o) for x, o in data]
    result = {}
    for r in range(n + 1):
        for combo in combinations(range(n), r):
            G = frozenset(combo)
            result[G] = [o for a, o in ag if G <= a]
    return result


def homogeneous_supracontexts(test, data):
    """Non-empty, deterministic supracontexts: (G, size, outcome)."""
    good = []
    for G, members in supracontexts(test, data).items():
        if members and len(set(members)) == 1:
            good.append((G, len(members), members[0]))
    return good


def classical_scores(test, data):
    """AM score per outcome: sum of size^2 over homogeneous supracontexts."""
    scores = defaultdict(int)
    for _G, size, outcome in homogeneous_supracontexts(test, data):
        scores[outcome] += size * size
    return dict(scores)


# ---------------------------------------------------------------------------
# The QAM circuit
# ---------------------------------------------------------------------------
def build_circuit(test, data):
    """
    Returns (circuit, keep_qubit, outcome_qubits, outcomes, outcome_index).

    Qubit layout:  [0 .. n-1] label qubits (the supracontext G)
                   [n]        "keep" ancilla (amplitude proportional to size)
                   [n+1 ..]   outcome register (binary-encoded predicted outcome)
    """
    n = len(test)
    outcomes = sorted({o for _x, o in data})
    n_obits = max(1, math.ceil(math.log2(len(outcomes))))
    outcome_index = {o: i for i, o in enumerate(outcomes)}

    good = homogeneous_supracontexts(test, data)
    if not good:
        raise ValueError("no homogeneous supracontexts — nothing to predict")
    s_max = max(size for _G, size, _o in good)

    label = list(range(n))
    keep = n
    obits = list(range(n + 1, n + 1 + n_obits))

    qc = QuantumCircuit(n + 1 + n_obits)
    qc.h(label)  # (1) superpose all 2^n supracontexts

    for G, size, outcome in good:
        # Control on the exact label pattern of G: X-conjugate the qubits whose
        # feature is NOT in G so that "all controls = 1" selects exactly |G>.
        zeros = [i for i in range(n) if i not in G]
        for z in zeros:
            qc.x(z)

        # (3) amplitude on `keep` proportional to size:
        #     R_y(theta)|0> = cos(theta/2)|0> + sin(theta/2)|1>, so choosing
        #     sin(theta/2) = size / s_max gives  P(keep=1 | G) = (size/s_max)^2.
        theta = 2 * math.asin(size / s_max)
        qc.append(RYGate(theta).control(n), label + [keep])

        # write this supracontext's (single) outcome into the outcome register
        ov = outcome_index[outcome]
        for k, ob in enumerate(obits):
            if (ov >> k) & 1:
                qc.mcx(label, ob)

        for z in zeros:
            qc.x(z)

    return qc, keep, obits, outcomes, outcome_index


def _bit(bitstring, qubit):
    """Value of `qubit` in a Qiskit probabilities/counts key (little-endian)."""
    return bitstring[::-1][qubit]


def qam_distribution(qc, keep, obits, outcomes, outcome_index):
    """
    Exact post-selected outcome distribution: condition on keep=1 (heterogeneous
    supracontexts contributed nothing there) and read the outcome register.
    """
    inv = {i: o for o, i in outcome_index.items()}
    probs = Statevector.from_instruction(qc).probabilities_dict()
    agg = defaultdict(float)
    total = 0.0
    for key, p in probs.items():
        if _bit(key, keep) != "1":
            continue
        ov = 0
        for k, ob in enumerate(obits):
            if _bit(key, ob) == "1":
                ov |= 1 << k
        o = inv.get(ov)
        if o is None:
            continue
        agg[o] += p
        total += p
    return {o: agg[o] / total for o in outcomes}, total


def qam_sample(qc, keep, obits, outcome_index, shots=4000, seed=1234):
    """Shots-based sampling (one measurement = one prediction), post-selected."""
    inv = {i: o for o, i in outcome_index.items()}
    sv = Statevector.from_instruction(qc)
    sv.seed(seed)
    counts = sv.sample_counts(shots)
    kept = defaultdict(int)
    for key, c in counts.items():
        if _bit(key, keep) != "1":
            continue
        ov = 0
        for k, ob in enumerate(obits):
            if _bit(key, ob) == "1":
                ov |= 1 << k
        o = inv.get(ov)
        if o is not None:
            kept[o] += c
    return dict(kept)


# ---------------------------------------------------------------------------
def main():
    outcomes = sorted({o for _x, o in DATA})

    scores = classical_scores(TEST, DATA)
    total = sum(scores.values())
    classical = {o: scores.get(o, 0) / total for o in outcomes}

    qc, keep, obits, oc, oi = build_circuit(TEST, DATA)
    quantum, keep_prob = qam_distribution(qc, keep, obits, oc, oi)

    print(f"test item        : {TEST}")
    print(f"exemplars        : {DATA}")
    print(f"qubits           : {qc.num_qubits}  (n label + 1 keep + outcome reg)")
    print()
    print("homogeneous supracontexts (G -> size, outcome):")
    for G, size, outcome in sorted(homogeneous_supracontexts(TEST, DATA),
                                   key=lambda t: (len(t[0]), sorted(t[0]))):
        feats = "{" + ",".join(map(str, sorted(G))) + "}"
        print(f"    G={feats:<9} size={size}  outcome={outcome}")
    print()
    print(f"classical AM scores : {scores}")
    print(f"classical AM probs  : " + ", ".join(f"{o}={classical[o]:.4f}" for o in outcomes))
    print(f"QAM (Born rule)     : " + ", ".join(f"{o}={quantum[o]:.4f}" for o in outcomes))
    print(f"P(keep=1) success   : {keep_prob:.4f}   (amplitude amplification would boost this)")

    ok = all(abs(classical[o] - quantum[o]) < 1e-9 for o in outcomes)
    print()
    print("MATCH ✓  QAM's Born-rule squaring reproduces classical AM."
          if ok else "MISMATCH ✗")

    emp = qam_sample(qc, keep, obits, oi)
    shots_total = sum(emp.values())
    print("sampled predictions : " +
          ", ".join(f"{o}={emp.get(o, 0) / shots_total:.3f}" for o in outcomes) +
          f"  ({shots_total} post-selected shots)")

    if not ok:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
