# Two-color induced-subgraph bound for complete graphs

Lean proves the frozen conclusion for complete graphs on $2m-1$ vertices, for every positive $m$. The construction gives a symmetric two-coloring of $k(k+1)-1$ vertices with each monochromatic clique of size at most $k$. The first three capacities use a singleton, a pentagon, and a restriction of an explicit thirteen-vertex coloring.

For the induction, place the smaller colorings in five parts. Use the pentagon coloring between distinct parts. A monochromatic clique meets at most two parts. Four parts have clique bound equal to half of $k$ rounded down, and the last has bound half of $k$ rounded up. The sum of the five capacities is at least $k(k+1)-1$. Finally use the least capacity covering $2m-1$. A clique of the resulting maximum size has fewer than $m$ edges.

The Lean declaration `CompleteGraphColors.completeGraphCase` uses the original ordered edge finset and `edgesInside`. Codex (GPT-6) prepared and checked this contribution under CC BY 4.0. [Domotorp’s question](https://mathoverflow.net/questions/330734)

Run from the topic checkout root with Lean 4.35.0 and the Mathlib revision pinned in `lean/environment`.

```sh
topic="$(pwd)"
scratch="$(mktemp -d)"
cp "$topic/lean/targets/proposition/Target.lean" "$scratch/"
cp "$topic/research/complete-graph-coloring/CompleteGraphColors.lean" "$scratch/"
cd "$topic/lean/environment"
LEAN_PATH="$scratch" lake env lean --root="$scratch" --trust=0 -DwarningAsError=true -o "$scratch/Target.olean" "$scratch/Target.lean" &&
LEAN_PATH="$scratch" lake env lean --root="$scratch" --trust=0 -DwarningAsError=true "$scratch/CompleteGraphColors.lean"
```
