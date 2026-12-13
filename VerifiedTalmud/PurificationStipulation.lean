import VerifiedTalmud.Catalog

/-!
SOURCE: Keritot 7b:14-16. Rava and Rabbi Yohanan distinguish Rabbi Yose’s concession for completing purification from the ordinary case.
MODEL: Model availability of the proposed conditional route for an uncertain pair requiring a stipulation. A separately established assignment of the offering needs no stipulation.
-/
namespace Talmud.PurificationStipulation
open Catalog

def test (v w : Person) (c p : Prop) := v=«rava» ∧ w=«rabbi-yochanan-b-napacha» ∧ (¬c ∨ p)

theorem criterion (c p : Prop) :
    test «rava» «rabbi-yochanan-b-napacha» c p ∧ ¬test «rava» «rabbi-yochanan-b-napacha» c False ↔ c ∧ p := by
  simp [test,«rava»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (p : Prop) :
    (test «rava» «rabbi-yochanan-b-napacha» True p ↔ test «rava» «rabbi-yochanan-b-napacha» False p) ↔ p := by
  simp [test,«rava»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.PurificationStipulation
