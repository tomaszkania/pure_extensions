import PureEmbeddings.PureInjectivity
import PureEmbeddings.CriterionMathlib
import Mathlib.Algebra.Module.ULift

/-!
# Abelian groups in an arbitrary universe

The ring `ℤ` lives in the base universe, while the general results on the
extension property assume that the ring and its modules share a universe.
Over `ULift.{u} ℤ`, as over `ℤ`, every scalar acts as an integer multiple.
Hence linear maps, solubility of finite systems and pure embeddings are the
same for both rings, and results for `ULift.{u} ℤ` transfer to abelian groups
in universe `u`.
-/
namespace PureEmbeddings.IntegerTransfer
open Cardinal

universe u

abbrev Z := ULift.{u} ℤ

/-- An abelian group regarded as a `ULift ℤ`-module, through its own `ℤ`-module structure. -/
abbrev liftZ (F : ModuleCat.{u} ℤ) : ModuleCat.{u} Z.{u} :=
  @ModuleCat.of Z.{u} _ F _ (@ULift.module ℤ F _ _ F.isModule)

/-- Every scalar of `ULift ℤ` acts as the corresponding integer multiple. -/
theorem smul_Z {X : Type*} [AddCommGroup X] {m : Module Z X} (r : Z) (x : X) :
    m.smul r x = @HSMul.hSMul ℤ X X _ r.down x := by
  have h : ((r.down : ℤ) : Z) = r := ULift.ext _ _ (by simp)
  have e : m.smul ((r.down : ℤ) : Z) x = @HSMul.hSMul ℤ X X _ r.down x :=
    @Int.cast_smul_eq_zsmul Z X _ _ m r.down x
  rw [h] at e
  exact e

theorem smul_int {X : Type*} [AddCommGroup X] {h : Module ℤ X} (n : ℤ) (x : X) :
    h.smul n x = @HSMul.hSMul ℤ X X _ n x :=
  int_smul_eq_zsmul h n x

/-- An additive function as a `ℤ`-linear map, for arbitrary `ℤ`-module structures. -/
def intLin {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {mX : Module ℤ X} {mY : Module ℤ Y}
    (φ : X → Y) (hφ : ∀ a b, φ (a + b) = φ a + φ b) : X →ₗ[ℤ] Y where
  toFun := φ
  map_add' := hφ
  map_smul' n x := by
    change φ (mX.smul n x) = mY.smul n (φ x)
    rw [smul_int, smul_int]
    exact map_zsmul (AddMonoidHom.mk' φ hφ) n x

/-- An additive function as a `ULift ℤ`-linear map, for arbitrary module structures. -/
def zLin {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {mX : Module Z.{u} X}
    {mY : Module Z.{u} Y} (φ : X → Y) (hφ : ∀ a b, φ (a + b) = φ a + φ b) : X →ₗ[Z.{u}] Y where
  toFun := φ
  map_add' := hφ
  map_smul' r x := by
    change φ (mX.smul r x) = mY.smul r (φ x)
    rw [smul_Z, smul_Z]
    exact map_zsmul (AddMonoidHom.mk' φ hφ) r.down x

theorem soluble_iff {X : Type u} [AddCommGroup X] {mZ : Module Z.{u} X} {mI : Module ℤ X}
    {m n : ℕ} (r : Fin m → Fin n → Z.{u}) (a : Fin m → X) :
    Soluble r a ↔ Soluble (fun i j => (r i j).down) a := by
  unfold Soluble
  have e (x : Fin n → X) (i : Fin m) :
      (∑ j, mZ.smul (r i j) (x j)) = ∑ j, mI.smul (r i j).down (x j) := by
    simp only [smul_Z, smul_int]
  constructor <;> rintro ⟨x,hx⟩ <;> refine ⟨x, fun i => ?_⟩
  · have := hx i; change (∑ j, mZ.smul (r i j) (x j)) = a i at this
    change (∑ j, mI.smul (r i j).down (x j)) = a i
    rwa [← e]
  · have := hx i; change (∑ j, mI.smul (r i j).down (x j)) = a i at this
    change (∑ j, mZ.smul (r i j) (x j)) = a i
    rwa [e]

/-- Purity is the same for `ℤ` and `ULift ℤ`, whatever module structures are used. -/
theorem isPureMap_iff {X Y : Type u} [AddCommGroup X] [AddCommGroup Y]
    {mX : Module Z.{u} X} {mY : Module Z.{u} Y} {nX : Module ℤ X} {nY : Module ℤ Y}
    (f : X →ₗ[Z.{u}] Y) (g : X →ₗ[ℤ] Y) (h : ⇑f = ⇑g) :
    IsPureMap f ↔ IsPureMap g := by
  constructor
  · rintro ⟨inj, refl⟩
    refine ⟨h ▸ inj, fun r a hs => ?_⟩
    let r' : Fin _ → Fin _ → Z.{u} := fun i j => ULift.up (r i j)
    have hs' : Soluble r' (f ∘ a) := by
      rw [soluble_iff (mI := nY), h]; exact hs
    exact (soluble_iff (mI := nX) r' a).1 (refl r' a hs')
  · rintro ⟨inj, refl⟩
    refine ⟨h ▸ inj, fun r a hs => ?_⟩
    rw [soluble_iff (mI := nY), h] at hs
    exact (soluble_iff (mI := nX) r a).2 (refl _ a hs)

/-- The extension property for an abelian group passes to its `ULift ℤ`-module structure. -/
theorem hasExtension_Z {κ : Cardinal.{u}} {F : ModuleCat.{u} ℤ} (hF : HasExtension κ F) :
    HasExtension κ (liftZ F) := by
  intro A B i f hB hi hf
  let A' : ModuleCat.{u} ℤ := ModuleCat.of ℤ A
  let B' : ModuleCat.{u} ℤ := ModuleCat.of ℤ B
  let i' := intLin (mX := A'.isModule) (mY := B'.isModule) i (map_add i)
  let f' := intLin (mX := A'.isModule) (mY := F.isModule) f (map_add f)
  have hi' := (isPureMap_iff i i' rfl).1 hi
  have hf' := (isPureMap_iff f f' rfl).1 hf
  obtain ⟨g, hg, hgi⟩ := hF A' B' i' f' hB hi' hf'
  let g' := zLin (mX := B.isModule) (mY := (liftZ F).isModule) g (map_add g)
  refine ⟨g', (isPureMap_iff g' g rfl).2 hg, DFunLike.ext _ _ fun a => ?_⟩
  exact DFunLike.congr_fun hgi a

/-- Pure-injectivity of the `ULift ℤ`-module structure gives pure-injectivity of the group. -/
theorem pureInjective_of_Z {F : ModuleCat.{u} ℤ}
    (h : IsPureInjective (liftZ F)) : IsPureInjective F := by
  intro A B i f hi
  let A' := liftZ A
  let B' := liftZ B
  let i' := zLin (mX := A'.isModule) (mY := B'.isModule) i (map_add i)
  let f' := zLin (mX := A'.isModule) (mY := (liftZ F).isModule) f (map_add f)
  obtain ⟨g, hg⟩ := h A' B' i' f' ((isPureMap_iff i' i rfl).2 hi)
  refine ⟨intLin (mX := B.isModule) (mY := F.isModule) g (map_add g), DFunLike.ext _ _ fun a => ?_⟩
  exact DFunLike.congr_fun hg a

theorem mk_Z : #(Z.{u}) = ℵ₀ := by simp [Z]

/-- An abelian group with the extension property is pure-injective, in every universe. -/
theorem pureInjective_of_hasExtension {κ : Cardinal.{u}} {F : ModuleCat.{u} ℤ}
    (hF : HasExtension κ F) (hk : ℵ₀ < κ) : IsPureInjective F :=
  pureInjective_of_Z ((hasExtension_Z hF).pureInjective hk (mk_Z.trans_lt hk))

/-- `EquationCriterion.uniformEquationExtension` for abelian groups in any universe. -/
theorem uniformEquationExtension {A B C F I : Type u}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup F]
    [Module ℤ A] [Module ℤ B] [Module ℤ C] [Module ℤ F]
    (μ : Cardinal.{u}) (hω : ℵ₀ ≤ μ) (hb : #B ≤ μ) (big : μ < #I)
    (i : A →ₗ[ℤ] B) (q : B →ₗ[ℤ] C) (f : A →ₗ[ℤ] F) (g : B →ₗ[ℤ] F)
    (into : (I →₀ C) →ₗ[ℤ] F) (exactAt : Function.Exact i q) (onto : Function.Surjective q)
    (agrees : g.comp i = f) (pureF : IsPureMap f) (pureInto : IsPureMap into) :
    ∃ h : B →ₗ[ℤ] F, IsPureMap h ∧ h.comp i = f := by
  let i' : A →ₗ[Z.{u}] B := zLin (mX := ULift.module) (mY := ULift.module) i (map_add i)
  let q' : B →ₗ[Z.{u}] C := zLin (mX := ULift.module) (mY := ULift.module) q (map_add q)
  let f' : A →ₗ[Z.{u}] F := zLin (mX := ULift.module) (mY := ULift.module) f (map_add f)
  let g' : B →ₗ[Z.{u}] F := zLin (mX := ULift.module) (mY := ULift.module) g (map_add g)
  let into' := zLin (mX := Finsupp.module _ _) (mY := ULift.module) into (map_add into)
  obtain ⟨h, hh, hhi⟩ := EquationCriterion.uniformEquationExtension μ hω (mk_Z.trans_le hω) hb big
    i' q' f' g' into' exactAt onto (DFunLike.ext _ _ fun a => DFunLike.congr_fun agrees a)
    ((isPureMap_iff f' f rfl).2 pureF) ((isPureMap_iff into' into rfl).2 pureInto)
  exact ⟨intLin h (map_add h), (isPureMap_iff h _ rfl).1 hh,
    DFunLike.ext _ _ fun a => DFunLike.congr_fun hhi a⟩

end PureEmbeddings.IntegerTransfer
