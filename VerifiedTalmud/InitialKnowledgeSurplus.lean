import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shevuot 1:2:3. Rabbi Bun (בון, here indexed under Jerusalem Abun as a spelling variant) argues that awareness at the end is already needed to bring the offering, suggesting a reference to initial awareness.
MODEL: Test the added force of each reading over the practical requirement alone. Ignore other grounds for an offering.
-/
namespace Talmud.InitialKnowledgeSurplus
open Catalog

def test (v : Person) (initial final earlyReading : Prop) := v=«rabbi-abun-jerusalem» ∧ final ∧ (earlyReading → initial)

theorem criterion (i f : Prop) :
    test «rabbi-abun-jerusalem» i f False ∧ ¬test «rabbi-abun-jerusalem» i f True ↔ f ∧ ¬i := by
  simp [test] at * <;> grind

theorem boundary (i : Prop) :
    (∀ f : Prop, test «rabbi-abun-jerusalem» i f False ↔ test «rabbi-abun-jerusalem» i f True) ↔ i := by
  constructor
  · intro h
    simpa [test] using h True
  · intro h f
    simp [test,h]

end Talmud.InitialKnowledgeSurplus
