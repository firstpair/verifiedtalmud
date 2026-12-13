import VerifiedTalmud.Catalog

/-!
SOURCE: Nazir 17a:3. Mar bar Rav Ashi distinguishes a shared effective vow from divergent liability.
MODEL: Hold the disputed conduct fixed and model the two positions on its additional consequence. Effect and liability are separate outputs.
-/
namespace Talmud.NazirEffectVersusPenalty
open Catalog

def test (v : Person) (e p : Prop) := e ∧ (v=«rabbi-yochanan-b-napacha» ∧ p ∨ v=«rabbi-shimon-b-lakish» ∧ ¬p)

theorem criterion (e p : Prop) :
    (test «rabbi-yochanan-b-napacha» e p ∨ test «rabbi-shimon-b-lakish» e p) ↔ e := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at * <;> grind

theorem boundary (e p : Prop) (h : test «rabbi-yochanan-b-napacha» e p) :
    test «rabbi-shimon-b-lakish» e (¬p) ∧ ¬test «rabbi-shimon-b-lakish» e p ∧ ¬test «rabbi-yochanan-b-napacha» (¬e) p := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at * <;> grind

end Talmud.NazirEffectVersusPenalty
