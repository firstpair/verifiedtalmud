import VerifiedTalmud.Catalog

/-!
SOURCE: Shevuot 38a:2–8, 38a:17–38b:2. Count false denials
assuming all underlying claims otherwise qualify.
DISPUTE: Shmuel via Rav Yehuda and Rabbi Yohanan on two teachers'
treatment of repeated singular denials, with or without "and".
MODELING: Extend five claimants to any nonempty group. A plural denial
is outside this first comparison. Distinguish a subtotal of itemized
denials from a count also including general denials. The latter dispute
is unassigned in the text. In the final question, allow even a mixture
of readings of the four short replies. The numbers alone cannot show
whether the replies were shortened, as the Gemara itself recognizes.
-/

namespace Talmud.OathCounts
open Catalog

def count (reader sage : Person) (joined : Bool) (others n : Nat) : Prop :=
  (sage = «rabbi-yehudah-b-ilai» ∧ n = if joined then others + 1 else 1) ∨
  (sage = «rabbi-meir» ∧
    ((reader = «shmuel-(amora)» ∧ n = if joined then 1 else others + 1) ∨
     (reader = «rabbi-yochanan-b-napacha» ∧ n = others + 1)))

theorem complementary (j : Bool) (k x y : Nat)
    (m : count «shmuel-(amora)» «rabbi-meir» j k x)
    (u : count «shmuel-(amora)» «rabbi-yehudah-b-ilai» j k y) :
    x + y = k + 2 ∧ (x = y ↔ k = 0) := by
  cases j <;> simp [count, «rabbi-meir», «rabbi-yehudah-b-ilai»,
    «shmuel-(amora)», «rabbi-yochanan-b-napacha»] at m u <;> omega

theorem agreement_under_yohanan (j : Bool) (k x y : Nat)
    (m : count «rabbi-yochanan-b-napacha» «rabbi-meir» j k x)
    (u : count «rabbi-yochanan-b-napacha» «rabbi-yehudah-b-ilai» j k y) :
    x = y ↔ j = true ∨ k = 0 := by
  cases j <;> simp [count, «rabbi-meir», «rabbi-yehudah-b-ilai»,
    «shmuel-(amora)», «rabbi-yochanan-b-napacha»] at m u ⊢ <;> omega

theorem distinguish_readers (j : Bool) (k x y : Nat)
    (s : count «shmuel-(amora)» «rabbi-meir» j k x)
    (r : count «rabbi-yochanan-b-napacha» «rabbi-meir» j k y) :
    (x ≠ y ↔ j = true ∧ 0 < k) ∧ x ≤ y := by
  cases j <;> simp [count, «rabbi-meir», «rabbi-yehudah-b-ilai»,
    «shmuel-(amora)», «rabbi-yochanan-b-napacha»] at s r ⊢ <;> omega

theorem common_assignment (j : Bool) (k n : Nat) :
    count «shmuel-(amora)» «rabbi-yehudah-b-ilai» j k n ↔
      count «rabbi-yochanan-b-napacha» «rabbi-yehudah-b-ilai» j k n := by
  simp [count, «rabbi-meir», «rabbi-yehudah-b-ilai»]

def subtotal (reporter : Person) (claimants kinds n : Nat) :=
  reporter = «rabbi-chiyya» ∧ n = claimants * kinds

theorem alternative_twenty (k n : Nat) :
    subtotal «rabbi-chiyya» k 4 n ↔
    ∃ m, subtotal «rabbi-chiyya» k 3 m ∧ n = m + k := by
  simp [subtotal]
  omega

theorem twenty_requires_context :
    subtotal «rabbi-chiyya» 5 4 20 ∧
    (∃ n, subtotal «rabbi-chiyya» 5 3 n ∧ n = 15 ∧ n + 5 = 20) := by
  simp [subtotal]

/-- First reply lists four claims. Of the remaining replies, expanded
are read as repeating the list and the others count once apiece. -/
def question (asker respondent : Person) (remaining expanded n : Nat) :=
  asker = «rava» ∧ respondent = «rav-nachman-b-yaakov» ∧ expanded ≤ remaining ∧
  n = 4 + 4 * expanded + (remaining - expanded)

theorem shortfall (k e n : Nat)
    (h : question «rava» «rav-nachman-b-yaakov» k e n) :
    n + 3*(k-e) = 4*(k+1) ∧ (n = 4*(k+1) ↔ e = k) := by
  unfold question at h
  omega

theorem the_twenty_argument (e n : Nat)
    (h : question «rava» «rav-nachman-b-yaakov» 4 e n)
    (t : subtotal «rabbi-chiyya» 5 4 n) : e = 4 := by
  have := shortfall 4 e n h
  unfold subtotal at t
  omega

theorem possible_counts (k n : Nat) :
    (∃ e, question «rava» «rav-nachman-b-yaakov» k e n) ↔
    4 + k ≤ n ∧ n ≤ 4*(k+1) ∧ (n-(4+k))%3 = 0 := by
  simp only [question, eq_self, true_and]
  constructor
  · rintro ⟨e,h⟩
    omega
  · intro h
    exact ⟨(n-(4+k))/3, by omega⟩

theorem group_size_matters :
    question «rava» «rav-nachman-b-yaakov» 16 0 20 ∧
    question «rava» «rav-nachman-b-yaakov» 4 4 20 := by
  simp [question]

end Talmud.OathCounts
