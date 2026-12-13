import VerifiedTalmud.Catalog

/-!
SOURCE: Bekhorot 33a:14-16. Rabbi Elazar son of Rabbi Shimon maintains the bar even if the blemished portion is in the pot at atonement.
MODEL: Contrast the two cutoff events, slaughter and consumption, using distinct ordered times.
-/
namespace Talmud.RemainingSanctity
open Catalog

def test (v : Person) (slaughter eaten atonement : Nat) := (if v=«rabbi-elazar-b-shimon» then eaten else slaughter)<atonement

theorem gap (s e a : Nat) :
    (s<a ∧ ¬test «rabbi-elazar-b-shimon» s e a) ↔ s<a ∧ a≤e := by
  simp [test] at * <;> omega

theorem later (s e a n : Nat) (h : a≤e) :
    test «rabbi-elazar-b-shimon» s e (a+n) ↔ e-a<n := by
  simp [test] at * <;> omega

end Talmud.RemainingSanctity
