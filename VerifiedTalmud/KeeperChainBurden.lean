import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Kiddushin 1:4:10. Eleazar charges the first keeper, Yoḥanan the second.
MODEL: Isolate the initial disagreement. Assume a single indivisible debt and compare the owner’s recovery if collection depends on the selected keeper’s means.
-/
namespace Talmud.KeeperChainBurden
open Catalog

def test (v : Person) (a b due : Nat) := v=«rabbi-elazar-b-pedat» ∧ due≤a ∨ v=«rabbi-yochanan-b-napacha» ∧ due≤b

theorem criterion (a b d : Nat) :
    test «rabbi-elazar-b-pedat» a b d ∧ ¬test «rabbi-yochanan-b-napacha» a b d ↔ b<d ∧ d≤a := by
  simp [test,«rabbi-elazar-b-pedat»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (a b : Nat) :
    (∀ d, test «rabbi-elazar-b-pedat» a b d ↔ test «rabbi-yochanan-b-napacha» a b d) ↔ a=b := by
  constructor
  · intro h
    have f := h a
    have g := h b
    simp [test,«rabbi-elazar-b-pedat»,«rabbi-yochanan-b-napacha»] at * <;> grind
  · intro h d
    simp [test,«rabbi-elazar-b-pedat»,«rabbi-yochanan-b-napacha»,h]

end Talmud.KeeperChainBurden
