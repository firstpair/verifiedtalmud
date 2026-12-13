import VerifiedTalmud.Catalog

/-!
SOURCE: Nedarim 21a:4-6. Rav Ashi answers a question about strict price bounds by analogy with exaggerated hospitality language.
MODEL: Use four and two dinars for sela and shekel. Test possible integral prices when each strict claim can be relaxed by an independently chosen allowance. No definitive vow ruling.
-/
namespace Talmud.BargainingVowBounds
open Catalog

def test (v : Person) (x a b : Nat) := v=«rav-ashi» ∧ (4<x+a ∧ x<2+b)

theorem criterion (x a b : Nat) (q : test «rav-ashi» x a b) :
    4≤a+b ∧ 5≤x+a := by
  simp [test] at * <;> grind

theorem boundary (a b : Nat) :
    test «rav-ashi» 3 a b ↔ 2≤a ∧ 2≤b := by
  simp [test] at * <;> grind

end Talmud.BargainingVowBounds
