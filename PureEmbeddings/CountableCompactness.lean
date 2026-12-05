import PureEmbeddings.MatrixCompact
import Mathlib.Data.Countable.Basic
import Mathlib.Algebra.BigOperators.Fin

/-! Over a countable ring there are only countably many one-variable matrix
subgroups. Finitely intersecting cosets of any one of them coincide. -/
namespace PureEmbeddings.MatrixDCC
open Finset
universe u v
variable {R : Type v} [Ring R] [Countable R]

instance : Countable (Code R) := by
  let pack (c : Code R) : Σ m : ℕ, Σ n : ℕ, (Fin m → R) × (Fin m → Fin n → R) :=
    ⟨c.rows,c.cols,c.lead,c.coeff⟩
  let unpack : (Σ m : ℕ, Σ n : ℕ, (Fin m → R) × (Fin m → Fin n → R)) → Code R :=
    fun ⟨m,n,a,b⟩ => ⟨m,n,a,b⟩
  exact (show Function.LeftInverse unpack pack from fun _ => rfl).injective.countable

omit [Countable R] in
/-- One representative of each finite matrix suffices. The representatives are
indexed by the quotient of the index set by equality of codes, which lies in the
universe of the module, together with the injective map to the codes. -/
theorem cosets_of_code_solver {M : Type u} [AddCommGroup M] [Module R M]
    (solve : ∀ (K : Type u) (code : K → Code R), Function.Injective code →
      ∀ (s : Germs.System R M ((k : K) × Fin (code k).rows) (Option ((k : K) × Fin (code k).cols))),
      s.FinitelySoluble → ∃ x, ∀ e, s.Holds x e)
    {J : Type u} (codes : J → Code R) (c : J → M)
    (hf : ∀ t : Finset J, ∃ x, ∀ j ∈ t, x - c j ∈ group (codes j) M) :
    ∃ x, ∀ j, x - c j ∈ group (codes j) M := by
  classical
  let K := Quotient (Setoid.ker codes)
  let code : K → Code R := Quotient.lift codes (fun _ _ h => h)
  have hcode : Function.Injective code := Setoid.ker_lift_injective codes
  let rep (k : K) : J := Quotient.out k
  have hrep (k : K) : codes (rep k) = code k := by
    conv_rhs => rw [← Quotient.out_eq k]
    rfl
  let Row := (k : K) × Fin (code k).rows
  let Var := Option ((k : K) × Fin (code k).cols)
  let s : Germs.System R M Row Var :=
    { width := fun a => (code a.1).cols + 1
      coeff := fun ⟨k,i⟩ => Fin.cases ((code k).lead i) ((code k).coeff i)
      var := fun ⟨k,_⟩ => Fin.cases none (fun j => some ⟨k,j⟩)
      rhs := fun ⟨k,i⟩ => (code k).lead i • c (rep k) }
  have holds (v : Var → M) (k : K) (i : Fin (code k).rows) :
      s.Holds v ⟨k,i⟩ ↔
        (code k).lead i • (v none - c (rep k)) + ∑ j, (code k).coeff i j • v (some ⟨k,j⟩) = 0 := by
    simp only [s,Germs.System.Holds,Fin.sum_univ_succ,Fin.cases_zero,Fin.cases_succ,smul_sub]
    constructor <;> intro h <;> rw [← sub_eq_zero] at * <;> abel_nf at * <;> assumption
  have fip : s.FinitelySoluble := by
    intro a
    let t := a.image (fun (w : Row) => rep w.1)
    obtain ⟨z,hz⟩ := hf t
    have hw (k : K) (hk : rep k ∈ t) : z - c (rep k) ∈ group (code k) M := by
      simpa only [hrep] using hz (rep k) hk
    let w (k : K) : Fin (code k).cols → M := if hk : rep k ∈ t then (hw k hk).choose else 0
    let v : Var → M := Option.elim' z (fun ⟨k,j⟩ => w k j)
    refine ⟨v, ?_⟩
    rintro ⟨k,i⟩ hi
    have hk : rep k ∈ t := Finset.mem_image.mpr ⟨⟨k,i⟩,hi,rfl⟩
    apply (holds v k i).mpr
    exact (by simpa only [v, w, Option.elim', dif_pos hk] using (hw k hk).choose_spec i)
  obtain ⟨v,hv⟩ := solve K code hcode s fip
  refine ⟨v none, fun j => ?_⟩
  let k : K := Quotient.mk _ j
  have mine : v none - c (rep k) ∈ group (codes j) M :=
    ⟨fun d => v (some ⟨k,d⟩), fun i => (holds v k i).mp (hv ⟨k,i⟩)⟩
  obtain ⟨z,hz⟩ := hf {j,rep k}
  have h1 := hz j (by simp)
  have h2 : z - c (rep k) ∈ group (codes j) M := by
    have := hz (rep k) (by simp)
    rwa [hrep] at this
  have both := (group (codes j) M).add_mem mine ((group (codes j) M).sub_mem h1 h2)
  convert both using 1
  abel

/-- Countably many equations suffice to intersect any family of finitely
intersecting one-variable matrix cosets over a countable ring. -/
theorem cosets_of_countable_solver {M : Type u} [AddCommGroup M] [Module R M]
    (solve : ∀ {E V : Type u} [Countable E] [Countable V] (s : Germs.System R M E V),
      s.FinitelySoluble → ∃ x, ∀ e, s.Holds x e) : MeetsCosets R M :=
  fun codes c fip => cosets_of_code_solver
    (fun K code hcode => by
      haveI : Countable K := hcode.countable
      exact solve) codes c fip

/-- For modules over any countable ring it suffices to test systems with
countably many rows and countably many variables. -/
theorem pureInjective_iff_countable_solver [Small.{u} R] {M : ModuleCat.{u} R} :
    IsPureInjective M ↔ ∀ {E V : Type u} [Countable E] [Countable V]
      (s : Germs.System R M E V), s.FinitelySoluble → ∃ x, ∀ e, s.Holds x e := by
  constructor
  · intro h E V _ _ s hs
    exact Germs.algebraically_compact h s hs
  · intro solve
    apply pureInjective_of_solver
    intro E V s hs
    apply solve_of_cosets _ s hs
    exact fun codes c fip => cosets_of_countable_solver solve codes c fip

end PureEmbeddings.MatrixDCC
