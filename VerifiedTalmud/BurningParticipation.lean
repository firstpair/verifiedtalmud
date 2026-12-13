import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yoma 6:6:10. Rabbi Ammi cites Rabbi Elazar on turning an olive bulk during burning. Preparation alone is distinguished.
MODEL: Compare a pooled quantity test with the cited quantity handled during burning. Leave the case of standing inside open.
-/
namespace Talmud.BurningParticipation
open Catalog

def test (v : Person) (teacher : Person) (_before during unit : Nat) := v=«rabbi-ammi» ∧ teacher=«rabbi-elazar-b-pedat» ∧ 0<unit ∧ unit≤during

theorem criterion (b d u : Nat) (h : 0<u) :
    u≤b+d ∧ ¬test «rabbi-ammi» «rabbi-elazar-b-pedat» b d u ↔ d<u ∧ u-d≤b := by
  simp [test,«rabbi-ammi»,«rabbi-elazar-b-pedat»] at * <;> grind

theorem boundary (b d u k : Nat) (_h : k≤b) (q : 0<u) :
    test «rabbi-ammi» «rabbi-elazar-b-pedat» (b-k) (d+k) u ↔ u-d≤k := by
  simp [test,«rabbi-ammi»,«rabbi-elazar-b-pedat»] at * <;> grind

end Talmud.BurningParticipation
