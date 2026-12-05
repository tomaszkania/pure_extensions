import PureEmbeddings.IntegerMultiplicity
import PureEmbeddings.IntegerTransfer

/-!
# The answer to Kostana's question

An abelian group of size κ with the extension property exists exactly when
κ^ℵ₀ = κ. This is Theorem B for the integers, which have countably many
maximal ideals. Abelian groups are `ℤ`-modules, and the ℤ-linear maps between
them are exactly the additive homomorphisms. To work in an arbitrary universe,
Theorem B is applied to `ULift ℤ` and transferred to `ℤ`.
-/
namespace PureEmbeddings
open Cardinal

universe u

/-- The least size of an abelian group with property (E_κ) is κ^ℵ₀. -/
theorem int_minimum (κ : Cardinal.{u}) (hκ : ℵ₀ < κ) :
    HasMinimum (R := ℤ) κ (κ ^ ℵ₀) := by
  have hZ : #(IntegerMultiplicity.Z.{u}) < κ := IntegerTransfer.mk_Z.trans_lt hκ
  have h := (theoremB IntegerMultiplicity.Z.{u} κ IntegerMultiplicity.not_isField_Z
    (max_lt hZ hκ)).1
  have hμ : max ℵ₀ #{p : Ideal IntegerMultiplicity.Z.{u} // p.IsMaximal} = ℵ₀ := by
    rw [IntegerMultiplicity.card_maximal_ideals_Z, max_self]
  simp only [hμ] at h
  refine ⟨?_, fun F hF => ?_⟩
  · obtain ⟨F, hF, hsize⟩ := h.1
    exact ⟨ModuleCat.of ℤ F, (IntegerMultiplicity.extension_iff F).1 hF, hsize⟩
  · exact h.2 (IntegerTransfer.liftZ F) (IntegerTransfer.hasExtension_Z hF)

/-- Kostana's Question 3.5: an abelian group of size κ with property (E_κ)
exists if and only if κ^ℵ₀ = κ. No regularity or inaccessibility of κ is assumed. -/
theorem kostana_answer (κ : Cardinal.{u}) (hκ : ℵ₀ < κ) :
    (∃ F : ModuleCat.{u} ℤ, HasExtension κ F ∧ #F = κ) ↔ κ ^ ℵ₀ = κ := by
  have h := int_minimum κ hκ
  constructor
  · rintro ⟨F, hF, hsize⟩
    exact le_antisymm (hsize ▸ h.2 F hF) (self_le_power κ one_le_aleph0)
  · intro he
    obtain ⟨F, hF, hsize⟩ := h.1
    exact ⟨F, hF, hsize.trans he⟩

end PureEmbeddings
