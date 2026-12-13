import VerifiedTalmud.Catalog

/-!
SOURCE: Bekhorot 10b:29-31. Rabbi Yose son of Judah’s one-shekel floor is challenged from both immediate redemption and comparison with a firstborn son.
MODEL: Use positive integral subdivisions of a shekel. Contrast the amount threshold alone with any positive price and the hypothetical five-shekel minimum.
-/
namespace Talmud.DonkeyRedemptionMinimum
open Catalog

def test (v : Person) (u x : Nat) := v=«rabbi-yose-b-yehudah» ∧ (0<u ∧ u≤x)

theorem criterion (u x : Nat) (h : 0<u) :
    0<x ∧ ¬test «rabbi-yose-b-yehudah» u x ↔ 0<x ∧ x<u := by
  simp [test] at * <;> grind

theorem boundary (u x : Nat) (q : test «rabbi-yose-b-yehudah» u x) :
    x<5*u ↔ x-u<4*u := by
  simp [test] at * <;> grind

end Talmud.DonkeyRedemptionMinimum
