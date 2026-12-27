# Mathematical scope

The four targets in P18-Lean/Question84.lean apply to any universe, a finite type of vertices and any simple graph. Decidable equality used internally is supplied by classical logic. All powers of x, y and t are independent. No external file of computations enters a proof.

| Paper | Source in P18-Lean/P18 | Check |
| --- | --- | --- |
| §1 | Packing, Polynomial, Natural | Supported permutations, fixed points counted as cycles, strict excedances, natural coefficients and injective scalar extension |
| §§1,4 | Components, Maximal, NoCut, Literal, ComponentRank, TuttePoly | Nonempty maximal connected subgraphs without a cut vertex, including isolated vertices, spanning subgraph components, nonnegative exponents and rounded block factors |
| §§2,3 | Orientation, Paths, Demand, Closure | Simultaneously realizable requests, extension to orders, exact kernel of evaluation and pointwise products |
| §§2,3 | Layers, SwapCount, Matchings, Incidence, MatchedRows | Vertex-disjoint families, residual matching bijection, mask for a complete pattern of ascent choices, degree box |
| §3 | Correction, LinearLayer | Single-cycle and complementary contributions. The first differing layer forces equality of the single-cycle contributions only under the corresponding table equality |
| §4 | Rooted, Induced, Sources, Tutte, BlockGraph, Reversal, Similarity, Bridge | Fixed-source count, blockwise common signs, reversal orbits and independent realizations |
| §§4,5 | Separation, Products, Boundary | Surjection, separation, all within-block pairs including diagonals, empty cases |
| §§2,5 | WordSpace, Bounded, Stabilization, Natural | Interpolation and dimension through degree N−1, equality at consecutive steps, exact natural-coefficient count |
| §5 | SplitGraph, Disconnected | Product of enumerators under interleaving orders |

Theorem 1 uses P18.classification and P18.number. The stopping test is P18.classification_stable. P18.classification_layers combines equations (4) and (5) of the paper with the class criterion. The space in the code is a linear quotient with products formed before projection. The proof uses joint evaluations of products, without requiring a ring instance on that quotient. The two directions of the same simple cycle are both included. The sign-coordinate implementation, concrete illustrations and literature comparisons are outside the formal theorem.
