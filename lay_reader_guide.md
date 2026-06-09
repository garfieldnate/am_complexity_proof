# Why Computing the Exact AM Score Is Computationally Hard
### A Plain-Language Guide for Linguists

> **What this document is.** The PDF proof establishes, with machine-verified
> certainty, that computing the exact Analogical Modeling score is
> **#P-complete** — a precise technical statement meaning it belongs to the
> hardest class of counting problems. This guide walks through the same proof in
> plain language, with diagrams and a running linguistic example, aimed at
> someone who uses AM in their research but hasn't studied complexity theory.

---

## Contents

1. [What "Hard" Means for Computers](#1-what-hard-means-for-computers)
2. [The Strategy: A Chain of Reductions](#2-the-strategy-a-chain-of-reductions)
3. [A Lightning Recap of AM](#3-a-lightning-recap-of-am)
4. [Step 1 — Vertex Covers and a Counting Trick](#4-step-1--vertex-covers-and-a-counting-trick)
5. [The Intermediate Problem](#5-the-intermediate-problem)
6. [Step 2 — Encoding the Problem as an AM Lookup](#6-step-2--encoding-the-problem-as-an-am-lookup)
7. [The Key Insight: Homogeneity Separates the Cases](#7-the-key-insight-homogeneity-separates-the-cases)
8. [Counting the Score](#8-counting-the-score)
9. [Putting It All Together](#9-putting-it-all-together)
10. [What This Means in Practice](#10-what-this-means-in-practice)

---

## 1. What "Hard" Means for Computers

### Easy vs. hard: the everyday version

Suppose you have a pile of 1000 scrabble tiles, all face-down. You want to know
whether any arrangement of them spells a valid English sentence. That's
genuinely hard — you'd have to try an astronomical number of arrangements.

Now suppose someone hands you a specific arrangement and asks: "Is *this* a
valid sentence?" That's easy — you just read it.

Computer scientists capture this difference precisely. "Hard to find, easy to
check" is the hallmark of the complexity class **NP**. Many linguistic and
combinatorial problems are NP-hard: finding the best parse, optimal alignment,
etc.

### Counting is even harder

Now suppose you don't just want to know *whether* a valid sentence exists — you
want to know *how many* there are. Suddenly the problem is much harder, because
even finding one is hard.

The class of counting problems that are this hard is called **#P** (read
"sharp-P" or "number-P"). It was introduced by Leslie Valiant in 1979.

```mermaid
flowchart TD
    sharpP["#P-complete\nCounting ALL solutions\n← Exact AM Scoring lives here"]
    np["NP-complete\nFinding ONE solution, or checking existence"]
    p["P\nSolvable quickly — e.g. sorting, shortest path"]
    sharpP -->|harder| np
    np -->|harder| p
    style sharpP fill:#c0392b,color:#fff,stroke:#922b21
    style np fill:#e67e22,color:#fff,stroke:#ca6f1e
    style p fill:#27ae60,color:#fff,stroke:#1e8449
```

A problem is **#P-complete** if:
- It is *in* #P (its answer can be verified efficiently), and
- Every other problem in #P can be converted into it (it's as hard as the
  hardest counting problem).

The proof in this project shows that computing the exact AM score is
#P-complete. This means no efficient algorithm is likely to exist — you'd have
to essentially enumerate all the possibilities.

---

## 2. The Strategy: A Chain of Reductions

### What is a "reduction"?

A **reduction** from Problem A to Problem B is a recipe that converts any
instance of A into an instance of B, such that solving B gives you the answer
to A.

Think of it like a universal adapter plug. If your adapter converts European
plugs to American sockets, then anywhere you can plug in an American device, you
can also plug in a European device. The American socket is "at least as
versatile" as the European plug.

In complexity theory: if A reduces to B, then B is **at least as hard** as A.
If A is known to be hard, then B must be hard too.

### The chain

The proof works via two reductions chained together:

```mermaid
flowchart LR
    vc["#VERTEX-COVER\nCounting vertex covers\nin a graph\n\nKNOWN to be #P-hard"]
    up["#∪℘\nCounting subsets\ncontained in a\nfamily of sets\n\nIntermediate stepping stone"]
    am["Exact AM Scoring\nComputing the\nAM score exactly\n\nTHEREFORE #P-hard"]
    vc -->|"reduces to"| up
    up -->|"reduces to"| am
    style vc fill:#c0392b,color:#fff,stroke:#922b21
    style up fill:#e67e22,color:#fff,stroke:#ca6f1e
    style am fill:#c0392b,color:#fff,stroke:#922b21
```

Each arrow means: "if you can solve the right problem quickly, you can solve
the left problem quickly by converting." Since the leftmost problem
(#VERTEX-COVER) is known to be #P-hard (Greenhill 2000), anything to its right
must be at least as hard.

The two reductions are proved in separate Lean 4 files. Let's walk through
each.

---

## 3. A Lightning Recap of AM

Before we dive into the proof, let's recall how AM works. Suppose you're
studying English past tense formation and you have a database of verbs with
known past tenses.

### Why AM is binary at classification time

You may know that AM classifiers routinely handle **nominal** (multi-valued)
attributes — vowel height with values {high, mid, low}, place of articulation
with values {labial, coronal, dorsal}, and so on. So why does this proof treat
everything as binary?

The answer is that the binarisation happens automatically at the moment of
classification. When you present a test item to the classifier, you compare it
attribute by attribute against every exemplar in the database. For each
attribute, the outcome of that comparison is a simple **match or mismatch**: the
exemplar either agrees with the test item on that attribute or it doesn't. A
nominal attribute with ten possible values still produces a single bit of
information per exemplar — "same as the test item" or "different."

For example, suppose an attribute is vowel quality with values {i, e, a, o, u}
and the test item has vowel quality *a*. Each exemplar is then classified as
either *matches on vowel quality* (its value is also *a*) or *does not match*.
That match/mismatch distinction is exactly a binary feature.

So by the time AM's algorithm runs, every attribute has already been collapsed
to a 0/1 value relative to the test item. The binary feature model used
throughout this proof is not a simplification — it is precisely the
representation that exists at classification time.

### The setup

**Exemplars** are your data points. Each has:
- A set of **features** (binary relative to the test item: either this exemplar
  matches the test item on this attribute, or it doesn't)
- An **outcome** (the classification — e.g., "regular -ed" vs. "irregular")

| Word | mono-syll. | voiced-final | alveolar-final | high-freq | irregular | Outcome |
|------|-----------|-------------|---------------|-----------|-----------|---------|
| walk | yes | no | yes | yes | no | regular |
| talk | yes | no | yes | yes | no | regular |
| bring | yes | no | no | yes | yes | irregular |
| sing | yes | no | no | yes | no | irregular |

**The test query** τ is the new word you want to classify — its features but
unknown outcome. Suppose our query has features {mono-syll, alveolar-final,
high-freq}.

### How AM computes a score

AM doesn't just look at the single "nearest neighbor" — it considers *all
subsets* of the query's features (the **powerset** of τ), and for each subset
it asks: "do the exemplars that match on *these* features all agree on their
outcome?"

A subset p of the query's features is called **homogeneous** if:
1. At least one exemplar in the database has all features in p, AND
2. The level of disagreement among those exemplars doesn't decrease if you add
   more features from τ (i.e., narrowing down doesn't reduce conflict — you're
   already in a "pure" region).

The **total score** for an outcome o sums up, over all homogeneous subsets, how
many exemplars in the fiber (the group sharing the same match pattern) have
outcome o. This is why AM is principled: it weights evidence by how "clean"
the analogical environment is.

### The key objects (with intuitive names)

| Symbol | Name | What it is |
|--------|------|------------|
| τ | query | the new item's features |
| D | database | all your exemplars |
| M | match set | the distinct "match fingerprints" τ produces against each exemplar |
| θ(x) | theta-fiber | the group of exemplars whose fingerprint is *exactly* x — called a **subset** in AM terminology |
| σ(p) | support | exemplars that have *all* features in pattern p — called a **supraset** in AM terminology |
| δ(p) | disagreement | number of disagreeing pairs within σ(p) |
| A | analogical set | all homogeneous patterns |
| c_x | coefficient | how many homogeneous patterns are sub-patterns of fingerprint x |

### Theta-fibers: grouping exemplars by their fingerprint

Once you have the match set M, you can sort all your exemplars into groups:
every exemplar lands in exactly one group depending on which fingerprint it
produced. Each such group is a **θ-fiber** (theta-fiber).

Using the verb database above with query τ = {mono-syll, alveolar-final,
high-freq}:

- *walk* and *talk* both share the same features as the full query, so their
  fingerprint is {mono-syll, alveolar-final, high-freq}. They land in the same
  fiber — and both happen to be regular.
- *bring* and *sing* both lack the alveolar-final feature, so their fingerprint
  is the smaller set {mono-syll, high-freq}. They form a second fiber — and
  both happen to be irregular.

| Fingerprint (match pattern) | θ-fiber members | Outcome(s) |
|-----------------------------|-----------------|------------|
| {mono-syll, alveolar-final, high-freq} | walk, talk | regular, regular |
| {mono-syll, high-freq} | bring, sing | irregular, irregular |

The fibers partition the database: every exemplar is in exactly one, and no
exemplar is in two. When AM computes a score for a given outcome, it can work
fiber by fiber — which is what makes the formula below tractable.

> **AM terminology note.** What this proof calls a θ-fiber is what AM
> practitioners call a **subset** — the set of exemplars that share
> *exactly* the same overlap with the query. The word "subset" here refers
> to a subset of the *data*, not a subset of features. A **supraset**, by
> contrast, is a broader grouping: all exemplars that share *at least* a
> given set of features with the query (what the proof calls the support
> σ(p)). Every subset is contained inside the supraset for the same
> feature pattern, but the supraset may include additional exemplars that
> also match on extra features.

The diagram below shows this for the verb example. The **supraset** of
{m} (blue + gold) spans four nodes of the lattice — every node in the
upward direction from {m}, because every exemplar is monosyllabic. The
**fiber/subset** for fingerprint {m,a,h} (gold, top node) is just one
point: walk and talk, whose overlap with the query is exactly {m,a,h} and
nothing more.

![Supraset σ({m}) shown in blue across four nodes; fiber θ({m,a,h}) in gold at one node](lattice_2_supraset_vs_fiber.png)

### The total score

The **total score** then simplifies (by the representation theorem) to:

$$\text{totalScore}(\tau, D, o) = \sum_{x \in M} c_x \cdot |\theta(x) \cap D_o|$$

where $D_o$ is the set of exemplars with outcome $o$. This is elegant: instead
of summing over all homogeneous patterns, you just sum over each fiber, weighted
by how many homogeneous sub-patterns that fiber's fingerprint has.

---

## 4. Step 1 — Vertex Covers and a Counting Trick

### What is a vertex cover?

A **graph** is a set of nodes (vertices) connected by edges. Here's a small
example with vertices A, B, C, D:

```mermaid
graph LR
    A((A)) --- B((B))
    A --- C((C))
    B --- D((D))
    C --- D((D))
```

Vertices V = {A, B, C, D}, Edges E = { {A,B}, {A,C}, {B,D}, {C,D} }.

A **vertex cover** is a subset T of vertices such that every edge has at least
one endpoint in T. In other words, T "guards" every edge.

Here are three examples. The green nodes are in the cover; the grey nodes are
not. Every edge must touch at least one green node.

**T₁ = {A, D}** — covers all four edges:

```mermaid
graph LR
    A((A)) --- B((B))
    A --- C((C))
    B --- D((D))
    C --- D
    classDef covered fill:#27ae60,color:#fff,stroke:#1e8449
    classDef bare fill:#ecf0f1,color:#2c3e50,stroke:#95a5a6
    class A,D covered
    class B,C bare
```

**T₂ = {B, C}** — also a valid cover:

```mermaid
graph LR
    A((A)) --- B((B))
    A --- C((C))
    B --- D((D))
    C --- D
    classDef covered fill:#27ae60,color:#fff,stroke:#1e8449
    classDef bare fill:#ecf0f1,color:#2c3e50,stroke:#95a5a6
    class B,C covered
    class A,D bare
```

**T₃ = {A, B, C, D}** — all vertices, trivially a cover:

```mermaid
graph LR
    A((A)) --- B((B))
    A --- C((C))
    B --- D((D))
    C --- D
    classDef covered fill:#27ae60,color:#fff,stroke:#1e8449
    class A,B,C,D covered
```

The problem **#VERTEX-COVER** asks: given a graph G, how many vertex covers
does G have? (Not just one — all of them, counted.)

This is known to be #P-hard (Greenhill 2000). There's no known efficient
algorithm for it.

### A beautiful counting trick

Here's the key insight. Consider the set of ALL subsets of V (that's the
**powerset** of V, written $\wp(V)$). It contains $2^{|V|}$ subsets. Each subset
of V is either a vertex cover or it isn't:

```mermaid
flowchart TD
    subgraph universe["All subsets of V — partitioned into two groups"]
        vc_box["VERTEX COVERS\ne.g. {A,D}, {B,C}, {A,B,C,D}, ..."]
        nvc_box["NON-VERTEX-COVERS = UCP(V, E)\ne.g. {}, {A}, {B}, {C}, ... (miss at least one edge)"]
    end
    style vc_box fill:#27ae60,color:#fff,stroke:#1e8449
    style nvc_box fill:#e74c3c,color:#fff,stroke:#922b21
```

Their sizes add up to the total number of subsets of V:

**UCP(V, E)** (Union of Complement Powersets) is the set of all T ⊆ V such
that some edge e exists with T ∩ e = ∅ — i.e., T misses at least one edge
entirely.

Equivalently, UCP(V, E) = ∪_{e ∈ E} ℘(V \ e): for each edge e, take all
subsets of V that avoid e entirely, then take the union.

Why does this equal non-vertex-covers? Because T is NOT a vertex cover
exactly when there exists some edge e that T doesn't touch at all — which is
exactly when T ⊆ V \ e for some e, which is exactly when T ∈ ℘(V \ e) for
some e, i.e., T ∈ UCP(V, E).

### The payoff

This gives us the key equation:

$$\#\text{VC}(G) \;+\; |\text{UCP}(V,E)| \;=\; 2^{|V|}$$

If you have an oracle (a magic black box) that can compute $|\text{UCP}(V, E)|$,
you immediately get the count by subtraction: $\#\text{VC} = 2^{|V|} - |\text{UCP}(V,E)|$.

So counting vertex covers reduces to computing |UCP(V, E)|. This is a
**polynomial-time Turing reduction**: the conversion is quick, and you only
call the oracle once.

---

## 5. The Intermediate Problem

We need a stepping stone between vertex-cover counting and AM scoring. The
right one turns out to be a general counting problem that UCP is secretly
already an example of.

### Defining #∪℘

The intermediate problem **#∪℘** (read "sharp union powersets") is:

> **Input:** A family of sets $\mathcal{F} = \{S_1, S_2, \ldots, S_k\}$,
> all subsets of some finite universe $U$.
>
> **Output:** $\bigl|\bigcup_{i} \wp(S_i)\bigr|$ — how many subsets $T$
> of $U$ are contained in *at least one* $S_i$.

In other words: pool together all the powersets of all the $S_i$, and count
how many distinct sets that gives you.

**Example:** U = {a, b, c},  F = { S₁ = {a,b},  S₂ = {b,c} }

| Collection | Contents |
|------------|----------|
| ℘(S₁) | {}, {a}, {b}, {a,b} |
| ℘(S₂) | {}, {b}, {c}, {b,c} |
| ℘(S₁) ∪ ℘(S₂) | {}, {a}, {b}, {c}, {a,b}, {b,c} — size **6** |
| NOT in the union | {a,c}, {a,b,c} — neither fits inside S₁ or S₂ |

### UCP is already an instance of #∪℘

Recall from Section 4 that:

$$\text{UCP}(V, E) = \bigcup_{e \in E} \wp(V \setminus e)$$

Look at the shape of that formula. It is a union of powersets — one powerset
per edge, where the set being powerset-ed is the edge complement $V \setminus e$.
That is *exactly* the #∪℘ problem, with the universe $U = V$ and the family
$\mathcal{F} = \{ V \setminus e \mid e \in E \}$ (one set per edge, each set
being "all vertices except those in edge $e$").

So the computation we need to solve vertex-cover counting —

$$\#\text{VC}(G) = 2^{|V|} - |\text{UCP}(V,E)|$$

— requires exactly one call to a #∪℘ oracle. This gives us the first reduction:

$$\#\text{VERTEX-COVER} \;\leq\; \#\cup\wp$$

Now we need to show the second: **#∪℘ ≤ Exact AM Scoring**.

---

## 6. Step 2 — Encoding the Problem as an AM Lookup

### The big idea

Given a family of sets F = {S₁, …, Sₖ}, each a subset of {0, 1, …, n−1},
we'll build an AM database D and a test query τ such that the AM score for
outcome 0 encodes the answer to the #∪℘ question.

The key design trick: add one extra "fresh" feature (call it feature n) that
acts like a tag on class-1 exemplars.

### The database construction

**Step 1 — Turn the universe into features.**
The universe $U$ has $n$ elements. We assign each element a unique integer
label, so $U = \{0, 1, \ldots, n{-}1\}$. Each of these integers becomes a
**binary feature** in the AM database: an exemplar either has that feature
(the corresponding element is "active") or it doesn't. This gives every
exemplar a feature space of size $n$ to start with — one slot per element
of $U$.

**Step 2 — Add one fresh feature.**
We then add a single extra feature, labelled $n$, that does not correspond
to any element of $U$. This "fresh" feature acts as a tag that marks
class-1 exemplars and, crucially, is absent from $d_0$ and from the
query's intersection with $d_0$. The total feature space therefore has
$n + 1$ dimensions: $\{0, 1, \ldots, n{-}1, n\}$.

**Step 3 — One exemplar per set, plus one sentinel.**
Each set $S_i \subseteq U$ becomes a class-1 exemplar whose active
features are exactly the elements of $S_i$, plus the fresh feature $n$.
Because $S_i \subseteq U = \{0,\ldots,n{-}1\}$, the exemplar for $S_i$
has $|S_i| + 1$ features active. Sets of different sizes produce exemplars
with different numbers of active features — that is fine, because AM treats
features as binary (present/absent), not as fixed-length vectors.

There is also one special class-0 exemplar $d_0$ that has *all* $n$ real
features active and the fresh feature absent. It plays the role of a
"sentinel": its presence is what makes heterogeneous patterns detectable
(they pull in both $d_0$ and some $d(S_i)$, causing disagreement).

| Exemplar | Features present | Outcome |
|----------|-----------------|---------|
| d₀ | {0, 1, …, n−1} — all real features, **no fresh feature n** | 0 |
| d(S₁) | S₁ ∪ {n} — members of S₁ plus the fresh feature | 1 |
| d(S₂) | S₂ ∪ {n} — members of S₂ plus the fresh feature | 1 |
| … | … | 1 |
| d(Sₖ) | Sₖ ∪ {n} | 1 |

**Test query τ** has ALL $n+1$ features active: $\{0, 1, \ldots, n{-}1, n\}$.

**Concrete example** with n = 3, F = { S₁ = {0,1}, S₂ = {1,2} }:

Here U = {0, 1, 2} (three elements, so n = 3), and the fresh feature is
**3** (= n). The full feature space is {0, 1, 2, 3}.

| Exemplar | Features present | Outcome |
|----------|-----------------|---------|
| d₀ | {0, 1, 2} — all of U, fresh feature **3** absent | 0 |
| d(S₁) | {0, 1, **3**} — members of S₁={0,1}, plus fresh feature **3** | 1 |
| d(S₂) | {1, 2, **3**} — members of S₂={1,2}, plus fresh feature **3** | 1 |

Test query τ = {0, 1, 2, **3**} — all four features, including the fresh one.

### What match patterns does τ produce?

Since τ has *all* features, intersecting τ with any exemplar's features just
gives back that exemplar's features:

| Exemplar | τ ∩ features | Match pattern |
|----------|-------------|---------------|
| d₀ | {0,1,2,3} ∩ {0,1,2} | **{0,1,2}** — called x_A, the "class-0 fingerprint" |
| d(S₁) | {0,1,2,3} ∩ {0,1,3} | {0,1,3} |
| d(S₂) | {0,1,2,3} ∩ {1,2,3} | {1,2,3} |

Match set M = { {0,1,2},  {0,1,3},  {1,2,3} }, one fingerprint per exemplar.

### The theta-fibers

Each fiber θ(x) groups exemplars with the same fingerprint:

| Fingerprint x | θ(x) | Class-0 count |
|---------------|------|---------------|
| x_A = {0,1,2} | { d₀ } | **1** |
| {0,1,3} | { d(S₁) } | 0 |
| {1,2,3} | { d(S₂) } | 0 |

**Crucial observation:** Only the fiber at x_A contains a class-0 exemplar. All
other fibers contain only class-1 exemplars. So when computing the score for
outcome 0, the sum collapses to just one term:

$$\text{totalScore}(\tau, D, 0) = c_{x_A} \times 1 \;+\; 0 \;+\; 0 \;+\; \cdots \;=\; c_{x_A}$$

The whole AM score for outcome 0 equals c_{x_A}: the number of homogeneous
sub-patterns of x_A.

---

## 7. The Key Insight: Homogeneity Separates the Cases

This is the mathematical heart of the proof. We need to understand exactly
which sub-patterns of x_A are homogeneous — because that determines c_{x_A}.

### Recall: what makes a pattern homogeneous?

A pattern p is homogeneous if:
1. Some exemplar in D has all features in p (support is non-empty), AND
2. The disagreement count δ(p) doesn't change as you add more features from τ
   (you're already in a "pure zone").

### Two cases for a sub-pattern p ⊆ x_A

Since p ⊆ x_A = {0,…,n−1}, the fresh feature n is NOT in p.

**Who is in σ(p)?** (Which exemplars have all features in p? — in AM terms, which exemplars are in the *supraset* for p?)

- **d₀ is always in σ(p):** because p ⊆ x_A = d₀'s features.
- **d(Sᵢ) is in σ(p) iff p ⊆ Sᵢ:** because d(Sᵢ).features = Sᵢ ∪ {n},
  and since n ∉ p, we have p ⊆ Sᵢ ∪ {n} iff p ⊆ Sᵢ.

So: **σ(p)  =  {d₀}  ∪  { d(Sᵢ) : p ⊆ Sᵢ }**

The following flowchart shows why homogeneity splits cleanly on this condition:

```mermaid
flowchart TD
    Start(["Pattern p ⊆ x_A\nnot containing fresh feature n"])
    Q{"Is p ⊆ Sᵢ\nfor some Sᵢ ∈ F?"}
    Start --> Q

    Q -->|"YES"| C1A["σ(p) = {d₀, d(Sᵢ)}\nOutcome 0 AND Outcome 1\n→ δ(p) > 0"]
    C1A --> C1B["Now extend: q = p ∪ {n}"]
    C1B --> C1C["d₀ lacks feature n\n→ d₀ is kicked out of σ(q)\nOnly class-1 exemplars remain\n→ δ(q) = 0"]
    C1C --> C1D["Disagreement dropped from positive to zero!\nHomogeneity requires it to stay the same."]
    C1D --> Bad(["p is NOT homogeneous"])

    Q -->|"NO"| C2A["σ(p) = {d₀} only\nSingle outcome → δ(p) = 0"]
    C2A --> C2B["For any larger q ⊇ p within τ:"]
    C2B --> C2C{"Does q\ncontain n?"}
    C2C -->|"YES"| C2D["d₀ kicked out\nOnly class-1 exemplars\n→ δ(q) = 0 ✓"]
    C2C -->|"NO"| C2E["q ⊆ x_A, same argument applies\n→ σ(q) = {d₀}, δ(q) = 0 ✓"]
    C2D --> Good(["p IS homogeneous"])
    C2E --> Good

    style Bad fill:#c0392b,color:#fff,stroke:#922b21
    style Good fill:#27ae60,color:#fff,stroke:#1e8449
    style Q fill:#e67e22,color:#fff,stroke:#ca6f1e
    style C2C fill:#e67e22,color:#fff,stroke:#ca6f1e
    style C1D fill:#c0392b,color:#fff,opacity:0.7
```

The lattice diagram makes this concrete for the verb example. Every node
containing **a** (alveolar-final) is green: only walk and talk have that
feature, so the agreement is always perfect and stable going upward. Every
node that lacks **a** is red: it pulls in both regular and irregular
exemplars, and extending the pattern upward toward {m,a,h} would
abruptly drop the disagreement — the instability that defines
heterogeneity.

![Boolean lattice of τ's feature subsets. Green = homogeneous, red = heterogeneous. Fibers (non-empty θ) are labelled with exemplar names.](lattice_1_homogeneity.png)

### The verdict

$$p \subseteq x_A \text{ is HOMOGENEOUS} \quad\iff\quad \forall S_i \in \mathcal{F},\; p \not\subseteq S_i$$

In other words: the homogeneous sub-patterns of x_A are exactly the subsets of
{0,…,n−1} that "avoid" all the sets in F.

---

## 8. Counting the Score

We now have:

$$c_{x_A} = \bigl|\{\,p \subseteq \{0,\ldots,n{-}1\} \mid \forall S_i \in \mathcal{F},\; p \not\subseteq S_i\,\}\bigr|$$

Let's also name the "bad" subsets — those contained in at least one $S_i$:

$$\text{UEP}(\mathcal{F}) = \bigcup_{S_i \in \mathcal{F}} \wp(S_i)$$

(UEP = Union of Embedded Powersets — this is precisely the $\#\cup\wp$ quantity we
wanted to compute!)

Every subset of $\{0,\ldots,n{-}1\}$ either avoids all $S_i$ (homogeneous) or fits
inside some $S_i$ (in UEP). There are $2^n$ subsets total, so:

$$c_{x_A} + |\text{UEP}(\mathcal{F})| = 2^n$$

And since $\text{totalScore}(\tau, D, 0) = c_{x_A}$:

$$\text{totalScore}(\tau, D, 0) + |\text{UEP}(\mathcal{F})| = 2^n$$

An oracle for AM scoring gives us $|\text{UEP}(\mathcal{F})| = 2^n - \text{totalScore}(\tau, D, 0)$,
which is exactly the $\#\cup\wp$ answer. So **#∪℘ reduces to exact AM scoring**.

### Worked example

n = 3, F = { S₁ = {0,1}, S₂ = {1,2} }.  
All subsets of x_A = {0,1,2} and their classification:

| Subset p | p ⊆ S₁={0,1}? | p ⊆ S₂={1,2}? | Classification |
|----------|--------------|--------------|----------------|
| {} | yes (∅ ⊆ everything) | yes | IN UEP (bad) |
| {0} | yes | no | IN UEP (bad) |
| {1} | yes | yes | IN UEP (bad) |
| {2} | no | yes | IN UEP (bad) |
| {0,1} | yes (= S₁) | no | IN UEP (bad) |
| {1,2} | no | yes (= S₂) | IN UEP (bad) |
| **{0,2}** | no | no | **HOMOGENEOUS** |
| **{0,1,2}** | no | no | **HOMOGENEOUS** |

c_{x_A} = **2**,  |UEP(F)| = **6**,  check: 2 + 6 = 8 = 2³ ✓

totalScore(τ, D, 0) = 2.  
Recovering |UEP(F)|: 2³ − 2 = **6** ✓

The two diagrams below show c_x for each of the two fingerprints in the
verb example. In each diagram, the **downset** of the fingerprint (all
nodes at or below it in the lattice) is coloured green or red; nodes
outside the downset are greyed out. The c_x count is simply the number
of green nodes.

**Fingerprint {m,a,h} — walk and talk (regular).**
The downset is the whole lattice. Four nodes are homogeneous (green), so
c_x = 4. Multiplied by 2 exemplars in the fiber: contribution = 8.

![c_x for fingerprint {m,a,h}: 4 green nodes in its downset](lattice_3_cx_mah.png)

**Fingerprint {m,h} — bring and sing (irregular).**
The downset is the bottom diamond: ø, {m}, {h}, {m,h}. All four are red
(heterogeneous), so c_x = 0. The irregular exemplars contribute nothing
to any outcome's score, regardless of how many there are.

![c_x for fingerprint {m,h}: 0 green nodes in its downset, all red](lattice_4_cx_mh.png)

---

## 9. Putting It All Together

Here is the complete chain with both key equations:

```mermaid
flowchart LR
    subgraph step1["Step 1  —  proved in Basic.lean"]
        vc["#VERTEX-COVER\nknown #P-hard"]
        eq1["Build F from edge complements.\nKey equation:\n#VC = 2^n − |UCP(V,E)|"]
        up["#∪℘"]
        vc -->|"reduces to"| up
    end
    subgraph step2["Step 2  —  proved in AM/Hardness.lean"]
        up2["#∪℘"]
        eq2["Build AM database D.\nKey equation:\n|UEP(F)| = 2^n − totalScore(τ,D,0)"]
        am["Exact AM Scoring\ntherefore #P-hard"]
        up2 -->|"reduces to"| am
    end
    up -.->|"same problem"| up2
    style vc fill:#c0392b,color:#fff,stroke:#922b21
    style am fill:#c0392b,color:#fff,stroke:#922b21
    style up fill:#e67e22,color:#fff,stroke:#ca6f1e
    style up2 fill:#e67e22,color:#fff,stroke:#ca6f1e
```

The construction in Step 2 is **polynomial**: if the family F has k sets over
n elements, the database has k+1 exemplars and n+1 features. This is linear
growth — fast.

The whole proof is machine-verified in Lean 4, meaning every logical step has
been checked by a computer proof assistant. There are no "hand-waving" gaps.

---

## 10. What This Means in Practice

### "So AM is broken?"

No! The hardness result is about *exact* scoring when the database and query
are adversarially designed (i.e., worst-case inputs). Real linguistic databases
have structure that makes the worst case very unlikely to arise. Three concrete
properties are worth naming:

**1. The match set M is bounded by database size, not feature-space size.**
The representation theorem (Section 5 of the Appendix; proved as part of this
project) rewrites the total score as a sum over M rather than over all $2^{|\tau|}$
feature subsets. There can be at most one fingerprint per exemplar, so $|M| \leq |D|$.
A database of 500 verbs with 30 binary features has at most 500 terms to sum
over — not the $2^{30} \approx 10^9$ that the worst case would require. The
hard instances in the proof need carefully constructed databases where each of
those 500 fingerprints creates a maximally complex homogeneity problem; real
corpora don't work that way.

**2. Sparse databases leave most of the lattice empty.**
The lattice of feature subsets has $2^{|\tau|}$ nodes, but only the nodes with
non-empty support $\sigma(p)$ require any real computation — empty nodes are
immediately non-homogeneous. If the database has $k$ exemplars, at most $k$
nodes can have non-empty support. Every other node can be pruned at zero cost.
The adversarial construction in the proof is specifically designed to make those
$k$ non-empty nodes interact badly with each other; typical linguistic data has
far simpler interactions.

**3. Linguistically motivated features tend to create clean homogeneous regions.**
The worst-case instances require a family of sets $\{S_1,\ldots,S_k\}$ that
covers the feature space in a maximally tangled way — every smallish feature
subset fits inside at least one $S_i$, making $c_x = 0$ for all fingerprints
and forcing the algorithm to explore deep into the lattice before finding
anything. In real AM studies, features are chosen precisely because they
*predict* the outcome: alveolar-final consonants are strong predictors of
regular past tense, high-frequency verbs cluster by morphological class, and
so on. This means homogeneous regions tend to appear at coarse granularities
(few features needed to separate the outcomes), and the computation terminates
early rather than having to descend to fine-grained subsets.

But the result does explain why:
- **Exact AM scoring is not parallelizable in an obvious way** — the problem is
  fundamentally about counting all exponentially many sub-patterns.
- **Approximations may be necessary for large datasets** — if you need the
  exact score and the database grows large, there is a theoretical floor below
  which no algorithm can reach (unless the widely-believed conjecture P ≠ #P is
  false).
- **Heuristics and approximations that AM practitioners use are not just
  convenience** — they are probably *necessary* in the worst case.

### The dual structure

Both reductions share the same elegant structure:

$$(\text{hard counting answer}) + (\text{oracle output}) = 2^n$$

So the hard answer is always recoverable by subtracting the oracle output from
a known power of 2. This complementary-counting trick is what makes both
reductions work.

### The representation theorem

An important auxiliary result (also proved in Lean) is the **Representation
Theorem** (Theorem 1 from Johnsen & Johansson 2005), which says:

$$\sum_{p \in A} |\sigma(p) \cap D_o| \;=\; \sum_{x \in M} c_x \cdot |\theta(x) \cap D_o|$$

This is what lets us collapse the complicated "sum over A" into the simpler
"sum over M" form. Without this theorem, the hardness argument would be much
harder to state cleanly.

---

## Glossary

| Term | Intuition |
|------|-----------|
| #P | The class of counting problems where you count all solutions, not just find one |
| #P-complete | As hard as any problem in #P; no efficient algorithm is known or expected |
| Reduction | A polynomial-time conversion from Problem A to Problem B; if B is solvable, so is A |
| Graph / vertex cover | A network of nodes and edges; a vertex cover is a set of nodes touching every edge |
| Powerset ℘(S) | The collection of ALL subsets of S (including ∅ and S itself) |
| #∪℘ | Count how many subsets of a universe are contained in at least one set of a given family |
| Exemplar | A stored data point in the AM database, with features and an outcome |
| Feature | A binary property that an exemplar may or may not have |
| Match pattern / fingerprint | The intersection of the query's features with an exemplar's features |
| θ-fiber | The group of exemplars sharing the same match pattern |
| Support σ(p) | The exemplars that have ALL features in pattern p |
| Disagreement δ(p) | Count of pairs in the support that disagree on outcome |
| Homogeneous | A pattern where disagreement doesn't decrease as you add more features |
| c_x | Number of homogeneous sub-patterns of fingerprint x |
| UCP(V, E) | Union of Complement Powersets: non-vertex-covers of a graph |
| UEP(F) | Union of Embedded Powersets: "bad" subsets that fit inside some Sᵢ |
| Fresh feature | An artificial extra feature (feature n) added to tag class-1 exemplars |

---

*This guide accompanies the Lean 4 proof in
`CountUnionFamilyPowersetsProof/`. The formal proof was developed with the
Mathlib library and contains no `sorry` placeholders — every claim is fully
machine-verified.*
