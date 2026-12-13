import VerifiedTalmud.Catalog

/-!
SOURCE: Shevuot 10b:2-4. Rabbi Shimon ben Yehuda transmits overlapping scopes for new moons, festivals and Yom Kippur.
MODEL: Rank the three occasions and their characteristic cases from one to three. Count inclusion rather than actual offerings.
-/
namespace Talmud.ExtendedAtonement
open Catalog

def test (v : Person) (occasion kind : Nat) := v=«rabbi-shimon-b-yehudah» ∧ 1≤kind ∧ kind≤occasion ∧ occasion≤3

theorem propagate (a b c : Nat) (h : test «rabbi-shimon-b-yehudah» a c) (k : a≤b) (p : b≤3) :
    test «rabbi-shimon-b-yehudah» b c ∧ 1≤a := by
  simp [test] at * <;> omega

theorem strict (a b : Nat) (h : a≤3) (k : b≤3) :
    (test «rabbi-shimon-b-yehudah» b b ∧ ¬test «rabbi-shimon-b-yehudah» a b) ↔ a<b := by
  simp [test] at * <;> omega

end Talmud.ExtendedAtonement
