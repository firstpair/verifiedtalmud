import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 63b:8-10. Ravin distinguishes one leg from two. Rav Huna puts both on two legs and adds the connecting chain as discriminator.
MODEL: Test the proposed ankle-chain classification on observations with one or two legs represented, prior to the vessel objection.
-/
namespace Talmud.GarterClassification
open Catalog

def test (v : Person) (two joined : Prop) := v=«ravin» ∧ two ∨ v=«rav-huna» ∧ two ∧ joined

theorem criterion (t j : Prop) :
    test «ravin» t j ∧ ¬test «rav-huna» t j ↔ t ∧ ¬j := by
  simp [test,«ravin»,«rav-huna»] at * <;> grind

theorem boundary (j : Prop) :
    (∀ t : Prop, test «ravin» t j ↔ test «rav-huna» t j) ↔ j := by
  constructor
  · intro h
    simpa [test,«ravin»,«rav-huna»] using h True
  · intro h t
    simp [test,«ravin»,«rav-huna»,h]

end Talmud.GarterClassification
