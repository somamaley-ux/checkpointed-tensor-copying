# The Cost of Checkpoints in Exact Tensor Copying

Lean proof companion for the manuscript by Amos Jay Maley. The central results are `CheckpointedCopying.dyadic_network_total_lower` and `CheckpointedCopying.dyadic_network_total_achieved` in [CheckpointedCopying.lean](CheckpointedCopying.lean). Together they give the exact normalized cost `k*n/2` for `k` completed dyadic rounds on the finite grid model under its midpoint cut demands.

Lean 4.34.1 checks the finite cut accounting for the dyadic checkpoint copying theorem. From this directory run `lake build`. The project imports Lean's bundled `Std`. The pin matches the Lean toolchain recorded in [OpenAI’s pinned mathematics release](https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6). This companion has no external Lake dependencies.

```sh
lake build
lake env lean -DwarningAsError=true CheckpointedCopying.lean
```

Import the compiled module with `import CheckpointedCopying`. For citation, use the GitHub permalink to the reviewed commit and name the declaration used.

## Mathematical scope

A wire has two ordered natural-number endpoints, a natural-number capacity, and price equal to their distance times capacity. The finite wire list permits parallel wires, zero capacities, and endpoints anywhere on the grid. The prefix identity in `Wire.coarea` computes the load summed over unit boundaries. The predicate `inside l r p` means `l < p ≤ r`. For every pair of nested boundaries around a new midpoint, the hypothesis of `checkpoint_cut_lower` requires its separating cut to have capacity at least `n`.

For `gaps` consecutive old intervals of width `2*radius`, `checkpoint_cut_lower` proves a gross cost of at least `gaps*radius*n`. The explicit wire list `directEdges` joins each old left endpoint to its midpoint. `directEdges_feasible` checks all the stated cuts. `directEdges_price` computes its price exactly and `directEdges_optimal` proves its optimality among feasible networks.

At stage `i` counted from zero there are `2^i` old intervals and each half-gap contains `r` grid-length units. For positive `r`, a length unit equals `1/(r*2^(i+1))` of the original interval. `accumulatedBill` doubles earlier charges when advancing to the next resolution. For any sequence of finite stage networks satisfying all the cut demands, `dyadic_network_total_lower` proves

```
r * (k*n*2^k) ≤ 2 * accumulatedBill (fun i => gross (nets i)) k
```

The last mesh has units of length `1/(r*2^k)`. Thus the physical cost is at least `k*n/2`. `dyadic_network_total_achieved` gives equality for the explicit sequence of old-to-midpoint wires. The one-stage price identity is `dyadic_stage_twice`.

The mathematical manuscript supplies the derivation of cut demand from tensor flattening rank, the local copying maps, and the passage to arbitrary real relay positions and logarithmic wire capacities. These are outside the Lean declarations. The formal development covers networks on every finite integral refinement separately, with integer capacities.

## Build evidence

`BUILD.txt` records compiler and Lake versions, hashes for the proof and project configuration, a Lake build, and a separate source check with warnings promoted to errors. Seven `#print axioms` commands audit the central declarations. Their reported axioms belong to Lean's standard foundation.
