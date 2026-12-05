# Extending pure embeddings of modules

A Lean 4 formalisation of the main results in Tomasz Kania's paper *Extending pure embeddings of modules* ([LaTeX](paper/Extending_pure_embeddings.tex), [PDF](paper/Extending_pure_embeddings.pdf)). The entry point is `import PureEmbeddings`. The hypotheses, including strict cardinal bounds, appear in the Lean statements.

## Results

| Paper | Main declaration | Content |
| --- | --- | --- |
| Theorem A | `PureEmbeddings.theoremA` | For arbitrary non-zero rings, the minimum is κ in the left pure-semisimple case. In the other case it lies between κ^ℵ₀ and κ^max(ℵ₀,\|R\|). A module of size κ with (E_κ) is unique, homogeneous below κ and universal up to κ. |
| Corollary 4.4 | `PureEmbeddings.countable_dichotomy` | Over a non-zero countable ring the minimum is κ or κ^ℵ₀. |
| Theorem B | `PureEmbeddings.theoremB` | The exact minimum over a non-field Dedekind domain S is κ^max(ℵ₀,\|Max S\|). The theorem gives the uniqueness criterion and the lower bound ν^(\|Max S\|+1) on the number of isomorphism types at the minimum (Proposition 6.1). |
| Kostana's question | `PureEmbeddings.kostana_answer` | For uncountable κ, an abelian group of size κ with (E_κ) exists if and only if κ^ℵ₀ = κ. |
| Theorem C | `PureEmbeddings.Groups.theoremC` | Kostana's supported product P_κ has size κ^{<κ} and has (E_κ) precisely at uncountable cofinality. The theorem includes the regularity criterion for full coordinate products, their splitting and pure-injectivity, and the lower bound ν^ℵ₀ on the number of optimal abelian groups (Proposition 7.2, Corollary 7.3). |
| Theorem D | `PureEmbeddings.theoremD` | For a non-field valuation domain with value group Γ, the minimum is κ^\|Γ\|. It is attained by a unique isomorphism type exactly when it equals κ. |

[Statements of A, B and D](PureEmbeddings/Statements.lean) · [Statement of C and definition of the group](PureEmbeddings/GroupsMathlib.lean) · [Definitions of purity, extension and minimum](PureEmbeddings/ModuleTheory.lean)

`IsPureMap` requires injectivity and reflection of solutions of finite linear systems. `HasExtension κ F` says that a pure embedding into F extends along a pure inclusion A → B whenever |B| < κ. `HasMinimum κ μ` includes a module attaining μ and a lower bound applying to every module with the extension property. The count of isomorphism types is witnessed by an indexed family of modules together with a proof that distinct indices give non-isomorphic modules.

All results are polymorphic in the Lean universe containing the modules and the cardinal κ, which is arbitrary subject only to uncountability and may be singular. In Theorems A, B and D the ring lives in the same universe. In Theorem C and the answer to Kostana's question the ring ℤ stays in the base universe; the general purity results they use allow the ring and the modules to lie in different universes, and [IntegerTransfer](PureEmbeddings/IntegerTransfer.lean) transfers the remaining cardinal arguments through `ULift ℤ`.

### Further formalised results

| Paper | Lean |
| --- | --- |
| Proposition 3.1 (extension criterion) | [`PureEmbeddings.extension_iff`](PureEmbeddings/ExtensionCriterion.lean) |
| Lemma 4.2 (well-ordered lower bound) | [`TransfiniteBranching`](PureEmbeddings/TransfiniteBranching.lean) |
| Corollary 5.1 (prime antichains) | [`PureEmbeddings.PrimeAntichain.lower`](PureEmbeddings/PrimeAntichain.lean) |
| Remark 7.1 (supported products of modules, for cf(κ) > max(ℵ₀,\|R\|)) | [`PureEmbeddings.SupportedModules.supported_pureInjective`](PureEmbeddings/SupportedModules.lean) |
| Co-cyclic embeddings in the proof of Proposition 7.2 | [`CocyclicEmbedding`](PureEmbeddings/CocyclicEmbedding.lean), [`GroupExtension`](PureEmbeddings/GroupExtension.lean) |

### Proved only in the paper

Proposition 5.2 and Corollary 5.3 (commutative Noetherian rings and finitely generated algebras), the k[[x,y]] example, the count of isomorphism types in Corollary 8.1, the local criterion at the end of Section 3, the identification of P_κ with the group (6.2), the cardinal-arithmetic examples in Section 7, the non-splitting pure copy of ℤ, and the results on pure-injective envelopes in Section 9.

## Building and checking

The project pins Lean 4.24.0 and a mathlib commit in [lean-toolchain](lean-toolchain) and [lakefile.toml](lakefile.toml). With [Elan](https://lean-lang.org/install/) installed, run

```sh
git clone https://github.com/tomaszkania/pure_extensions
cd pure_extensions
lake exe cache get
lake build
lake env lean Audit.lean
```

The last command prints the signatures of the main theorems and their axioms. It then checks every declaration in the `PureEmbeddings` namespace and fails if any depends on an axiom other than `propext`, `Classical.choice` and `Quot.sound`, in particular on `sorryAx`. The [GitHub workflow](.github/workflows/check.yml) runs these steps and compiles the paper on every push.

To typeset the paper, run `pdflatex Extending_pure_embeddings.tex` three times in [paper/](paper/).
