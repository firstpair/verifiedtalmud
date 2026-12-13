import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 13a:8-10. Rabbi Yirmeya distinguishes two teachers by the decisive date. Rava proposes a single teacher instead.
MODEL: Under Rabbi Yirmeya’s reconstruction, compare the rival relationship at marriage and at death over a single half-open interval.
-/
namespace Talmud.RivalDates
open Catalog

def test (v : Person) (start finish marriage death : Nat) := v=«rabbi-yirmeyah» ∧ ¬((start≤marriage ∧ marriage<finish) ↔ (start≤death ∧ death<finish))

theorem endOnly (s f m d : Nat) (h : s≤m) (k : m≤d) :
    test «rabbi-yirmeyah» s f m d ↔ m<f ∧ f≤d := by
  simp [test] at * <;> omega

theorem beginOnly (s f m d : Nat) (h : d<f) (k : m≤d) :
    test «rabbi-yirmeyah» s f m d ↔ m<s ∧ s≤d := by
  simp [test] at * <;> omega

end Talmud.RivalDates
