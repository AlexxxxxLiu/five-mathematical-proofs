import BinaryProfile
import TableReduction

/-! Complete subunit spectra in every positive degree for finite
groups. All the restrictions on the support and the restricted
algebras are derived here from the original hypotheses. -/
open Module Finset Representation ScalarRecover JointScalar
open PowerDetect CharacterSupport SmallParameters
open scoped Classical
set_option autoImplicit false
noncomputable section

open SpectrumTable TableReduction OrbitTrace
namespace FiniteSpectrum

variable {G V : Type*} [Group G] [Fintype G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V]  (A B : Representation ℂ G V)
    [A.IsIrreducible] [B.IsIrreducible] (hn : 0 < finrank ℂ V) (hne : ¬Nonempty (A.Equiv B))
include hn hne

/-- The algebraic classification behind both spectra. -/
theorem shape (hs : Small A B) : Shape A B := by
  by_cases ha : rankA A B ≤ 2
  · exact Or.inl ha
  have hr := TinyReduction.reduce A B hn hne hs (by omega)
  rcases hr with he|h|h
  · exact Or.inr he
  · have ht : 4 ≤ (S A B).card := by
      rcases h with ⟨_,hd,_⟩|⟨_,hd,_⟩|⟨_,hd,_⟩ <;> omega
    exact (NoSixRow.eliminate (CycleCover.support A B) (TraceTriangle.sparse A B hn hne hs ht) h).elim
  have ht : 4 ≤ (S A B).card := by
    rcases h with ⟨_,hd,_⟩|⟨_,hd,_⟩|⟨_,hd,_⟩|⟨_,hd,_⟩ <;> omega
  exact (BinaryProfile.eliminate A B hn hne hs (TraceTriangle.sparse A B hn hne hs ht) h).elim

/-- The trace density below the threshold has a unique denominator. -/
theorem trace (hs : finrank ℂ V ^ 2 * (trSupport A B).card < Fintype.card G) :
    ∃! m : ℕ, 2 ≤ m ∧ TR A B m := by
  have hs' := (small_iff A B).mpr hs
  obtain ⟨m,hm,he⟩ := TableReduction.trace A B hn hne hs' (shape A B hn hne hs')
  refine ⟨m,⟨hm,he⟩,?_⟩
  rintro l ⟨hl,h⟩
  unfold TR at h he
  rw [mul_assoc] at h he
  exact unique_value Fintype.card_pos hl hm h he

/-- The two tests agree pointwise in the small polynomial regime.
The possible denominators satisfy the full arithmetic table. -/
theorem polynomial (hs : finrank ℂ V ^ 2 * (FullFactors.disagreements A B).card < Fintype.card G) :
    (∀ x : G, A.character x = B.character x ↔ (A x).charpoly = (B x).charpoly) ∧
    ∃! m : ℕ, Listed (finrank ℂ V) m ∧ PR A B m ∧ TR A B m := by
  obtain ⟨m,hm,hp⟩ := TableReduction.polynomial A B hn hne hs
    (shape A B hn hne (small_of_poly A B hs))
  have ht : TR A B m := (ratio A B hn hne).mpr ((ratio_poly A B hn hne hs).mp hp)
  refine ⟨SmallFactors.trace_test A B hn hne hs,m,⟨hm,hp,ht⟩,?_⟩
  rintro l ⟨hl,h,_⟩
  unfold PR at h hp
  rw [mul_assoc] at h hp
  exact unique_value Fintype.card_pos hl.1 hm.1 h hp

theorem necessity {m : ℕ} (hm : 2 ≤ m) (he : PR A B m) :
    Listed (finrank ℂ V) m := by
  have hs : SmallPoly A B := by
    apply Nat.lt_of_mul_lt_mul_left (a:=m)
    rw [←mul_assoc,←show _ = _ from he]
    exact Nat.mul_lt_mul_of_pos_right (by omega) Fintype.card_pos
  exact TableReduction.necessity A B hn hne (shape A B hn hne (small_of_poly A B hs)) hm he

omit hn hne in
theorem attain {n m : ℕ} (hn' : 0 < n) (hm : 2 ≤ m) :
    Realized false n m ∧ (Realized true n m ↔ Listed n m) := by
  have h := table n m hn' hm
  refine ⟨h.1,⟨?_,h.2⟩⟩
  rintro ⟨G,V,_,_,_,_,_,A,B,hd,ha,hb,hne,he⟩
  subst n
  exact necessity A B hn' hne hm he

omit hn hne in
theorem joint_iff {n m : ℕ} (hn' : 0 < n) (hm : 2 ≤ m) :
    ParityDesign.Joint n (m-1) m ↔ Listed n m :=
  ⟨fun h => (attain hn' hm).2.mp (ParityDesign.joint_realized h),SpectrumTable.joint⟩

#print axioms shape
#print axioms trace
#print axioms polynomial
#print axioms attain
#print axioms joint_iff
end FiniteSpectrum
