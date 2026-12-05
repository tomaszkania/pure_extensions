import PureEmbeddings.TheoremB
import Mathlib.NumberTheory.NumberField.Basic

/-!
# The answer to Kostana's question

An abelian group of size κ with the extension property exists exactly when
κ^ℵ₀ = κ. This is the case S = ℤ of Theorem B, since ℤ has countably many
maximal ideals. Abelian groups are `ℤ`-modules, and the ℤ-linear maps
between them are exactly the additive homomorphisms.
-/
namespace PureEmbeddings
open Cardinal

theorem int_maximal_countable : #{p : Ideal ℤ // p.IsMaximal} ≤ ℵ₀ := by
  have : Countable (Ideal ℤ) := by
    refine Function.Injective.countable
      (f := fun I : Ideal ℤ => Submodule.IsPrincipal.generator I) ?_
    intro I J h
    rw [← Ideal.span_singleton_generator I, ← Ideal.span_singleton_generator J]
    exact congrArg (fun x : ℤ => Ideal.span {x}) h
  exact Cardinal.mk_le_aleph0

/-- The least size of an abelian group with property (E_κ) is κ^ℵ₀. -/
theorem int_minimum (κ : Cardinal.{0}) (hκ : ℵ₀ < κ) :
    HasMinimum (R := ℤ) κ (κ ^ ℵ₀) := by
  have hS : max #ℤ ℵ₀ < κ := by simpa [Cardinal.mk_int] using hκ
  have h := (theoremB ℤ κ Int.not_isField hS).1
  have hμ : max ℵ₀ #{p : Ideal ℤ // p.IsMaximal} = ℵ₀ := max_eq_left int_maximal_countable
  simpa only [hμ] using h

/-- Kostana's Question 3.5: an abelian group of size κ with property (E_κ)
exists if and only if κ^ℵ₀ = κ. No regularity or inaccessibility of κ is assumed. -/
theorem kostana_answer (κ : Cardinal.{0}) (hκ : ℵ₀ < κ) :
    (∃ F : ModuleCat.{0} ℤ, HasExtension κ F ∧ #F = κ) ↔ κ ^ ℵ₀ = κ := by
  have h := int_minimum κ hκ
  constructor
  · rintro ⟨F, hF, hsize⟩
    exact le_antisymm (hsize ▸ h.2 F hF) (self_le_power κ one_le_aleph0)
  · intro he
    obtain ⟨F, hF, hsize⟩ := h.1
    exact ⟨F, hF, hsize.trans he⟩

end PureEmbeddings
