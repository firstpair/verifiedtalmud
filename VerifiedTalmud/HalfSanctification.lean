import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 8a:8-10. The dispute about sanctifying halves receives Rav Ashi’s distinction between transport from home and sanctification in a vessel.
MODEL: Apply the whole-at-home condition to both reconstructions, assessing only these two stages after the fact.
-/
namespace Talmud.HalfSanctification
open Catalog

def test (v : Person) (wholeHome wholeVessel : Prop) := wholeHome ∧ (v=«rabbi-elazar-b-pedat» ∨ wholeVessel)

theorem difference (h w : Prop) :
    test «rabbi-elazar-b-pedat» h w ∧ ¬test «rabbi-yochanan-b-napacha» h w ↔ h ∧ ¬w := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-elazar-b-pedat»] at * <;> grind

theorem agreement (h w : Prop) :
    (test «rabbi-elazar-b-pedat» h w ↔ test «rabbi-yochanan-b-napacha» h w) ↔ (h → w) := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-elazar-b-pedat»] at * <;> grind

end Talmud.HalfSanctification
