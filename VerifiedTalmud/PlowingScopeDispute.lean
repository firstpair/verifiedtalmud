import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sanhedrin 7:5:6. Eleazar and Yoḥanan differ on the legal consequence of plowing in the seventh year.
MODEL: Test whether the enumerated prohibitions reach an unlisted operation of the plowing type. Hold common procedural requirements fixed.
-/
namespace Talmud.PlowingScopeDispute
open Catalog

def test (v : Person) (listed plowing : Prop) := (v=«rabbi-elazar-b-pedat» ∧ (listed ∨ plowing)) ∨ v=«rabbi-yochanan-b-napacha» ∧ listed

theorem criterion (l p : Prop) :
    test «rabbi-elazar-b-pedat» l p ∧ ¬test «rabbi-yochanan-b-napacha» l p ↔ p ∧ ¬l := by
  simp [test,«rabbi-elazar-b-pedat»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (l p : Prop) :
    test «rabbi-yochanan-b-napacha» l p → test «rabbi-elazar-b-pedat» l p ∧ test «rabbi-elazar-b-pedat» l False := by
  simp [test,«rabbi-elazar-b-pedat»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.PlowingScopeDispute
