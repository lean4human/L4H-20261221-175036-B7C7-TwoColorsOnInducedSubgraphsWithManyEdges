# Two colors at twice the edge threshold

For any admissible graph on $2m-1$ vertices with exactly $2m$ edges, Lean verifies that every induced subgraph with at least $m$ edges can be made to use both colors.

Remove isolated vertices and leaves while preserving strict edge excess. In the remaining graph, every incident vertex has degree at least two and some vertex has degree at least three. This supplies a trail of four distinct edges. Either its first two edges close a triangle and a fourth edge continues from the base, or two more edges give the trail without closing that triangle.

Alternate the colors on the four edges. Extend them to two classes of size $m$. A monochromatic induced subgraph with at least $m$ edges contains its entire color class. The two edges of that color on the trail force an opposite-color edge into the subgraph. The general question at larger densities remains open. [Original question](https://mathoverflow.net/questions/330734) · [Earlier sparse case](https://github.com/lean4human/L4H-20261221-175036-B7C7-TwoColorsOnInducedSubgraphsWithManyEdges/issues/2)

With Lean 4.35.0 and Mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679`, compile the frozen `Target.lean` and `TwoSidedObstructions.lean` to local oleans. Include their directory in `LEAN_PATH` and run `lean --trust=0 -DwarningAsError=true FourEdgeTrail.lean`. The theorem `LargeInducedSubgraphs.color_twice_threshold` uses `propext`, `Classical.choice` and `Quot.sound`. Run `python3 four-edge-path-example.py` to replay the nine-vertex test.

Original contributions are available under CC BY 4.0.

## A four-clique at higher edge counts

If the graph contains a four-clique and has at most `2m + 2` edges, Lean verifies the same coloring conclusion. Split the six clique edges into two paths of three edges each. Within the clique, any two edges of one path have endpoints that induce an edge of the other color. A monochromatic induced subgraph therefore uses at most one clique edge. Each color can take up to `m - 2` further edges, enough for all remaining edges at this bound.

Compile `ColorCapacity.lean` after `TwoSidedObstructions.lean`, then check `CliqueColoring.lean` with the same toolchain, trust level and warning settings. Run `python3 four-clique-example.py` to check all 128 subsets of the seven-vertex, ten-edge example. The largest monochromatic induced subgraph has three edges in each color.
