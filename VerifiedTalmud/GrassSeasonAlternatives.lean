import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 100b:7-9. Rami bar Abba’s report is followed by alternative resolutions using grass condition or season.
MODEL: Take the English reading that green grass is restricted in the first explanation, and summer is the restricted case for green grass in the second. Do not infer the latter rule for dry grass.
-/
namespace Talmud.GrassSeasonAlternatives
open Catalog

def test (v : Person) (r g s : Prop) := v=«rami-b-abba» ∧ (g ∧ (r → s))

theorem criterion (g s : Prop) :
    test «rami-b-abba» False g s ∧ ¬test «rami-b-abba» True g s ↔ g ∧ ¬s := by
  simp [test] at * <;> grind

theorem boundary (r g : Prop) :
    test «rami-b-abba» r g True ∧ ¬test «rami-b-abba» r g False ↔ g ∧ r := by
  simp [test] at * <;> grind

end Talmud.GrassSeasonAlternatives
