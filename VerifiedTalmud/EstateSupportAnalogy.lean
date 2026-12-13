import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Ketubot 4:8:8. Rabbi Eleazar ben Azariah transfers the sons’ inheritance timing to daughters’ contractual support.
MODEL: Use d for death and t for claim time. Compare immediate support on contractual grounds with the proposed common strict lower bound, using ordered events. The inference gives no positive entitlement or separate lifetime duties.
-/
namespace Talmud.EstateSupportAnalogy
open Catalog

def test (v : Person) (s c : Prop) (d t : Nat) := v=«rabbi-elazar-b-azaryah» ∧ ((s → d<t) ∧ (c → d<t))

theorem criterion (s c : Prop) (d t : Nat) (q : test «rabbi-elazar-b-azaryah» s c d t) (h : t≤d) :
    ¬s ∧ ¬c := by
  simp [test] at * <;> grind

theorem boundary (d t : Nat) :
    test «rabbi-elazar-b-azaryah» False True d t ∧ test «rabbi-elazar-b-azaryah» False False d t ↔ d<t := by
  simp [test] at * <;> grind

end Talmud.EstateSupportAnalogy
