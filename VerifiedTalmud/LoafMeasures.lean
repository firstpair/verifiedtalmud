import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 82b:14,18–23 and 83a:6–18.
MODELING: One kav = 72 ticks. The raw price gives 36 ticks per
two-meal loaf, before the grocer's share. Apply the two deductions
as in the English reading of the wood distinction. The later se'a
problem starts with the reported integers 144, 173, 207 and 217,
without inferring an exact historical conversion. In 83a:16
שבעין נכי חדא is 69. The English reads "seventy less one-third".
The residual seven twentieths are explicitly omitted at 83a:13.
-/

namespace Talmud.LoafMeasures
open Catalog

def netMeal (interpreter teacher : Person) (wood : Bool) (m : Nat) :=
  interpreter = «rav-chisda» ∧ teacher = «rabbi-yohanan-b-berokah» ∧
  (if wood then 3*(2*m) = 2*36 else 2*(2*m) = 36)

def thirdLoaf (teacher : Person) (m : Nat) :=
  teacher = «shimon-bar-yochai» ∧ 3*(3*m) = 72

theorem meals_per_kav (wood : Bool) (m count : Nat)
    (h : netMeal «rav-chisda» «rabbi-yohanan-b-berokah» wood m) :
    count*m = 72 ↔ count = if wood then 6 else 8 := by
  cases wood <;> simp [netMeal] at h ⊢
  · rw [show m = 9 by omega]
    omega
  · rw [show m = 12 by omega]
    omega

theorem gap (wood : Bool) (m n : Nat)
    (h : netMeal «rav-chisda» «rabbi-yohanan-b-berokah» wood m)
    (s : thirdLoaf «shimon-bar-yochai» n) :
    n < m ∧ (m-n = 1 ↔ wood = false) ∧ (m-n = 4 ↔ wood = true) := by
  cases wood <;> simp [netMeal, thirdLoaf] at h s ⊢ <;> omega

theorem exact_parity (m cut : Nat) (h : thirdLoaf «shimon-bar-yochai» m) :
    2*m+cut = 36 ↔ cut = 20 := by
  unfold thirdLoaf at h
  omega

def sent (reporter sender measurer : Person) (count : Nat) :=
  reporter = «rav-dimi» ∧ sender = «bonyos» ∧ measurer = «rabi» ∧ count = 217

def corrected (teacher : Person) (base count : Nat) :=
  teacher = «rabi» ∧ 21*base / 20 = count

theorem recover_measure (n base : Nat) (h : sent «rav-dimi» «bonyos» «rabi» n) :
    corrected «rabi» base n ↔ base = 207 := by
  unfold sent at h
  simp [corrected]
  omega

theorem residual (n : Nat) (h : sent «rav-dimi» «bonyos» «rabi» n) :
    21*207 = 20*n + 7 ∧ 20*n < 21*207 ∧ 21*207 < 20*(n+1) := by
  unfold sent at h
  omega

theorem challah_too_small (n : Nat) (h : sent «rav-dimi» «bonyos» «rabi» n) :
    207*25 < 24*n ∧ 207*24 < 23*n := by
  unfold sent at h
  omega

theorem whole_count_injective (a b n : Nat)
    (h : corrected «rabi» a n) (k : corrected «rabi» b n) : a = b := by
  unfold corrected at h k
  omega

theorem no_exact_third (base : Nat) (h : base = 144 ∨ base = 173 ∨ base = 207) :
    3*(207-144) ≠ base := by
  omega

/-- Uniform error allowance on both "close" comparisons, in egg units. -/
def approximate (reader : Person) (margin : Nat) :=
  reader = «rabbi-yirmeyah» ∧
  207/3 ≤ 207-144+margin ∧ 144/2 ≤ 207/3+margin

theorem least_margin (margin : Nat) :
    approximate «rabbi-yirmeyah» margin ↔ 6 ≤ margin := by
  simp [approximate]
  omega

theorem third_after_truncation (n : Nat) (h : sent «rav-dimi» «bonyos» «rabi» n) :
    n = 3*(144/2)+1 ∧ 21*207 - 20*3*(144/2) = 27 := by
  unfold sent at h
  omega

end Talmud.LoafMeasures
