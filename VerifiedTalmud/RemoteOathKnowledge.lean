import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Nedarim 3:2:6. Rabbi Yoḥanan distinguishes two from three and Rabbi Elazar admits a geographically remote third knower.
MODEL: Use local count at least two and at most one additional remote knower, comparing vain-oath classification alone.
-/
namespace Talmud.RemoteOathKnowledge
open Catalog

def test (v : Person) (r : Prop) (n : Nat) := v=«rabbi-yochanan-b-napacha» ∧ 3≤n ∨ v=«rabbi-elazar-b-pedat» ∧ (3≤n ∨ r ∧ 2≤n)

theorem criterion (r : Prop) (n : Nat) :
    test «rabbi-elazar-b-pedat» r n ∧ ¬test «rabbi-yochanan-b-napacha» r n ↔ r ∧ n=2 := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-elazar-b-pedat»] at * <;> grind

theorem boundary (n : Nat) (h : 2≤n) :
    (test «rabbi-yochanan-b-napacha» True n ↔ test «rabbi-elazar-b-pedat» True n) ↔ 3≤n := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-elazar-b-pedat»] at * <;> grind

end Talmud.RemoteOathKnowledge
