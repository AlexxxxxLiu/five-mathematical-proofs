import CubeSpectrum
import PrimeClassification

/-! The constructive direction of the complete subunit table for
actual finite groups. The index m denotes the normalized value 1-1/m.
No subgroup analysis or numerical sieve is assumed. -/
open Module Finset Representation OrbitTrace ParityDesign
open scoped Classical
set_option autoImplicit false
noncomputable section
namespace SpectrumTable

def Listed (n m : ℕ) : Prop :=
  2 ≤ m ∧ ((∃ a : ℕ, n = 2^a) ∨
    (m.Prime ∧ ∃ a b : ℕ, n = 2^a * m^(b+1)) ∨
    (m = 9 ∧ ∃ a b : ℕ, n = 2^(a+1) * 3^(b+1)))

theorem joint {n m : ℕ} (h : Listed n m) : Joint n (m-1) m := by
  obtain ⟨hm,h⟩ := h
  rcases h with ⟨a,rfl⟩|⟨hp,a,b,rfl⟩|⟨rfl,a,b,rfl⟩
  · exact CubeSpectrum.power_two a hm
  · cases a with
    | zero => simpa using CubeSpectrum.prime_power hp (b+1)
    | succ a => exact CubeSpectrum.even_mixed hp a (b+1)
  · exact CubeSpectrum.eight_ninths a (b+1)

theorem table (n m : ℕ) (hn : 0 < n) (hm : 2 ≤ m) :
    Realized false n m ∧ (Listed n m → Realized true n m) :=
  ⟨(AllTraceExamples.all n m hn hm).1,fun h => joint_realized (joint h)⟩

theorem prime_equiv {n p : ℕ} (hn : 0 < n) (hp : p.Prime) (hd : p ∣ n) :
    Realized true n p ↔ ∀ l : ℕ, l.Prime → l ∣ n → l = 2 ∨ l = p := by
  rw [← PrimeClassification.attainable_iff hn hp hd]
  rfl

theorem joint_of_attainable {n m : ℕ} (hm : 2 ≤ m)
    (h : Realized true n m) : Joint n (m-1) m := by
  obtain ⟨G,V,_,_,_,_,_,A,B,hd,ha,hb,hne,he⟩ := h
  have h' : (m-1) * Fintype.card G = m * n^2 * (FullFactors.disagreements A B).card := he
  have hs : finrank ℂ V^2 * (FullFactors.disagreements A B).card < Fintype.card G := by
    apply Nat.lt_of_mul_lt_mul_left (a:=m)
    rw [hd,← mul_assoc,←h']
    exact Nat.mul_lt_mul_of_pos_right (by omega) Fintype.card_pos
  have hn : 0 < finrank ℂ V := by
    have hh : 0 < m * n^2 * (FullFactors.disagreements A B).card :=
      h' ▸ Nat.mul_pos (by omega) Fintype.card_pos
    by_contra! hz
    rw [←hd,Nat.eq_zero_of_le_zero hz] at hh
    simp at hh
  exact ⟨G,V,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    A,B,hd,ha,hb,hne,SmallFactors.trace_test A B hn hne hs,h'⟩

#print axioms table
#print axioms joint
#print axioms prime_equiv
end SpectrumTable
