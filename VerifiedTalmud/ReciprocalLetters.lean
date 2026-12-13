import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Batra 10:3:1-2. Rabbi Isaac asks about reciprocal repair of Ḥanan and Nani after a one-letter limit is stated.
MODEL: Compare two possible extensions of the limit, per copy or across both. Count missing letters only and leave the question open.
-/
namespace Talmud.ReciprocalLetters
open Catalog

def test (v : Person) (upper lower : Nat) (perCopy : Prop) := v=«rabbi-yitzhak» ∧ (upper+lower≤1 ∨ (perCopy ∧ upper≤1 ∧ lower≤1))

theorem separation (a b : Nat) :
    test «rabbi-yitzhak» a b True ∧ ¬test «rabbi-yitzhak» a b False ↔ a=1 ∧ b=1 := by
  simp [test] at * <;> omega

theorem oneSided (a b : Nat) (h : a=0 ∨ b=0) :
    (test «rabbi-yitzhak» a b True ↔ test «rabbi-yitzhak» a b False) ∧ (test «rabbi-yitzhak» a b False ↔ max a b≤1) := by
  simp [test] at * <;> omega

end Talmud.ReciprocalLetters
