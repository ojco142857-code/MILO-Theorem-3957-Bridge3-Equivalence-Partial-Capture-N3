import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Int.Basic

/-!
Bloque 8.568 (Puente 3 unitario en N3): estructuras autocontenidas de `Matriz8568.lean`.
-/

namespace MILO.T3

structure Base where
  p : ℕ
  m : ℕ
  pri : Nat.Prime p
  pos : 1 ≤ m
  cl : p % 4 = 1
  N : ℤ
  hN : N = (p : ℤ) ^ (2 * m)
  z2_re : ℤ
  z2_im : ℤ
  norma : z2_re ^ 2 + z2_im ^ 2 = N
  four : N % 4 = 1
  hi : 25 ≤ N

def Base.z4_re (b : Base) : ℤ := b.z2_re ^ 2 - b.z2_im ^ 2
def Base.z4_im (b : Base) : ℤ := 2 * b.z2_re * b.z2_im

def Doble (R I U V : ℤ) : Prop :=
  ∀ r i : ℤ, (r = R ∨ r = -R) → (i = I ∨ i = -I) →
    ∃ w : ℤ, w ^ 2 = 2 * (U ^ 2 + V ^ 2 + r * U + i * V)

def Libre (b : Base) (D : ℤ) : Prop := ¬ ((b.p : ℤ) ∣ D)

def Parcial (l e : ℕ) (D : ℤ) : Prop :=
  (l : ℤ) ^ 2 ∣ D ∧ ¬ (l : ℤ) ^ (2 * e) ∣ D

lemma baseNI (b : Base) :
    b.z4_re ^ 2 + b.z4_im ^ 2 = b.N ^ 2 ∧ b.z4_re % 2 = 1 ∧ (4 : ℤ) ∣ b.z4_im := by
  unfold Base.z4_re Base.z4_im
  refine ⟨by rw [← b.norma]; ring, by have := b.four; have := b.norma; omega, ?_⟩
  have e (z : ℤ) : z ^ 2 % 2 = z % 2 := by
    rw [sq, Int.mul_emod]
    rcases (show z % 2 = 0 ∨ z % 2 = 1 by omega) with h | h <;> rw [h] <;> decide
  have d : (2 : ℤ) ∣ b.z2_re * b.z2_im := by
    apply Int.dvd_of_emod_eq_zero
    rw [Int.mul_emod]
    have h := b.norma
    have h' := b.four
    rcases (show b.z2_re % 2 = 0 ∨ b.z2_im % 2 = 0 by
      have := e b.z2_re; have := e b.z2_im; omega) with k | k <;> simp [k]
  obtain ⟨a, ha⟩ := d
  exact ⟨a, by linarith⟩

lemma gauss {a b c d Q H : ℤ} (q : a ^ 2 + b ^ 2 = Q ^ 2) (r : c ^ 2 + d ^ 2 = H ^ 2) :
    Doble (a * c - b * d) (a * d + b * c) (a * c + b * d) (-a * d + b * c) := by
  intro e f he hf
  rcases he with rfl | rfl <;> rcases hf with rfl | rfl
  · exact ⟨2 * c * Q, by linear_combination -4 * c ^ 2 * q⟩
  · exact ⟨2 * a * H, by linear_combination -4 * a ^ 2 * r⟩
  · exact ⟨2 * b * H, by linear_combination -4 * b ^ 2 * r⟩
  · exact ⟨2 * d * Q, by linear_combination -4 * d ^ 2 * q⟩

lemma invierte {R I U V : ℤ} (h : Doble R I U V) (n : R ^ 2 + I ^ 2 = U ^ 2 + V ^ 2) :
    Doble U V R I := by
  intro a b e f
  rcases e with rfl | rfl <;> rcases f with rfl | rfl
  · obtain ⟨w, hw⟩ := h R I (.inl rfl) (.inl rfl); exact ⟨w, by linarith⟩
  · obtain ⟨w, hw⟩ := h R (-I) (.inl rfl) (.inr rfl); exact ⟨w, by linarith⟩
  · obtain ⟨w, hw⟩ := h (-R) I (.inr rfl) (.inl rfl); exact ⟨w, by linarith⟩
  · obtain ⟨w, hw⟩ := h (-R) (-I) (.inr rfl) (.inr rfl); exact ⟨w, by linarith⟩

lemma producto (q r : Base) :
    let R := q.z4_re * r.z4_re - q.z4_im * r.z4_im
    let I := q.z4_re * r.z4_im + q.z4_im * r.z4_re
    let U := q.z4_re * r.z4_re + q.z4_im * r.z4_im
    let V := -q.z4_re * r.z4_im + q.z4_im * r.z4_re
    25 ≤ q.N * r.N ∧ (q.N * r.N) % 4 = 1 ∧ R ^ 2 + I ^ 2 = (q.N * r.N) ^ 2 ∧
    U ^ 2 + V ^ 2 = (q.N * r.N) ^ 2 ∧ (4 : ℤ) ∣ I ∧ R % 2 ≠ 0 ∧ (4 : ℤ) ∣ V ∧ U % 2 ≠ 0 := by
  obtain ⟨nq, oq, dq⟩ := baseNI q
  obtain ⟨nr, orr, dr⟩ := baseNI r
  dsimp only
  have h : (q.z4_re * r.z4_re) % 2 = 1 := by rw [Int.mul_emod, oq, orr]; decide
  have t := dvd_mul_of_dvd_left dq r.z4_re
  have j := dvd_mul_of_dvd_left dq r.z4_im
  refine ⟨by nlinarith [q.hi, r.hi], by rw [Int.mul_emod, q.four, r.four]; decide, ?_, ?_,
    dvd_add (dvd_mul_of_dvd_right dr _) t, by omega, dvd_add (dvd_mul_of_dvd_right dr _) t, by omega⟩
  all_goals rw [mul_pow, ← nq, ← nr]; ring

/-- Teorema #3957 (`equivalenciaPuente`, `FORMAL_N3/Matriz8568.lean`, L199--L202):
Equivalencia exacta del cierre completo de `Puente 3` con la exclusión de matrices que
presentan captura parcial (`Residuo s`). -/
theorem equivalenciaPuente {DatosN3 : Type*} (numero : DatosN3 → ℕ)
    (Matriz : DatosN3 → Prop) (Residuo : DatosN3 → Prop)
    (desdeMatriz : ∀ s, Matriz s)
    (parcialNecesaria : ∀ s, numero s = 3 → Residuo s) :
    (∀ s, numero s = 3 → Matriz s → False) ↔ (∀ s, numero s = 3 → Residuo s → False) := by
  constructor
  · exact fun h s n _ => h s n (desdeMatriz s)
  · exact fun h s n _ => h s n (parcialNecesaria s n)

end MILO.T3
