# Claude Code Instructions

## Building the proof

```bash
lake build
```

## Documentation

Human-readable documentation lives in `blueprint/src/content.tex` and compiles
to a PDF via LeanBlueprint.  To rebuild:

```bash
cd blueprint && leanblueprint pdf
# output: blueprint/print/print.pdf
```

(The entry point is `blueprint/src/print.tex`; do not run bare `latexmk` from
`blueprint/src`, which scatters build artifacts there instead of into
`blueprint/print/`.)
