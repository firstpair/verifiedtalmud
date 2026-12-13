import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Eruvin 7:1:6. Jonah and Yose transmit the ladder dimensions, one from Mar Uqban and one from Rav Nahman bar Jacob. Which transmitted which is unspecified.
MODEL: Fixed ladder, uniform intervals measured in whole handbreadths, both side posts included in width. Isolate these two tests.
-/
namespace Talmud.LadderClearance
open Catalog

def fits (report : Person) (gap tread posts : Nat) :=
  report = «rav-nachman-b-yaakov» ∧ gap < 3 ∧ 4 ≤ tread + posts

theorem requiredPosts (gap t p : Nat) :
    fits «rav-nachman-b-yaakov» gap t p ↔ gap ≤ 2 ∧ 4 - t ≤ p := by
  simp [fits]
  omega

theorem widen (g t p : Nat) :
    (¬ fits «rav-nachman-b-yaakov» g t p ∧ fits «rav-nachman-b-yaakov» g t (p+1)) ↔
    g < 3 ∧ t+p = 3 := by
  simp [fits]
  omega

theorem impossible (g t : Nat) :
    (∀ p, ¬ fits «rav-nachman-b-yaakov» g t p) ↔ 3 ≤ g := by
  constructor
  · intro k
    have := k 4
    simp [fits] at this
    omega
  · intro k p
    simp [fits]
    omega

end Talmud.LadderClearance
