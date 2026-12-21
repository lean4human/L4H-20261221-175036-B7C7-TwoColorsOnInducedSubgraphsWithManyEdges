# Two colors at twice the edge threshold

For any admissible graph on $2m-1$ vertices with exactly $2m$ edges, Lean verifies that every induced subgraph with at least $m$ edges can be made to use both colors.

Remove isolated vertices and leaves while preserving strict edge excess. In the remaining graph, every incident vertex has degree at least two and some vertex has degree at least three. This supplies a trail of four distinct edges. Either its first two edges close a triangle and a fourth edge continues from the base, or two more edges give the trail without closing that triangle.

Alternate the colors on the four edges. Extend them to two classes of size $m$. A monochromatic induced subgraph with at least $m$ edges contains its entire color class. The two edges of that color on the trail force an opposite-color edge into the subgraph. The general question at larger densities remains open. [Original question](https://mathoverflow.net/questions/330734) · [Earlier sparse case](https://github.com/lean4human/L4H-20261221-175036-B7C7-TwoColorsOnInducedSubgraphsWithManyEdges/issues/2)

With Lean 4.35.0 and Mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679`, compile the frozen `Target.lean` and `TwoSidedObstructions.lean` to local oleans. Include their directory in `LEAN_PATH` and run `lean --trust=0 -DwarningAsError=true FourEdgeTrail.lean`. The theorem `LargeInducedSubgraphs.color_twice_threshold` uses `propext`, `Classical.choice` and `Quot.sound`. Run `python3 four-edge-path-example.py` to replay the nine-vertex test.

Original contributions are available under CC BY 4.0.
