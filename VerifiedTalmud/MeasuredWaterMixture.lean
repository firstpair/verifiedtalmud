import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Avodah Zarah 5:11:1-2. The Mishnah distinguishes like kinds from taste. Ḥizqiah compares locally measured water to wine in wine.
MODEL: Restrict to positive contamination in the compared wine and water cases. Leave the bare name Ḥizqiah unresolved.
-/
namespace Talmud.MeasuredWaterMixture
open Catalog

def test (same measured taste : Prop) := same ∨ measured ∨ taste

theorem criterion (s t : Prop) :
    test s True t ∧ ¬test s False t ↔ ¬s ∧ ¬t := by
  simp [test] at * <;> grind

theorem boundary (s m : Prop) :
    (∀ t : Prop, test s m t) ↔ s ∨ m := by
  constructor
  · intro h
    simpa [test] using h False
  · intro h t
    simp [test] at * <;> grind

end Talmud.MeasuredWaterMixture
