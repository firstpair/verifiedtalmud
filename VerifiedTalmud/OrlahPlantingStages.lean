import VerifiedTalmud.Catalog

/-!
SOURCE: Avodah Zarah 48b:19. Rabbi Yose distinguishes propagation by a twig from planting a prohibited nut. Rav reports a concession after subsequent propagation.
MODEL: Separate initial permission from a resulting combined-growth case. Model the explicit concession with layering and grafting both present, without resolving the objection.
-/
namespace Talmud.OrlahPlantingStages
open Catalog

def test (v : Person) (fruit layer graft : Prop) := v=«rabbi-yose-b-chalafta» ∧ ¬fruit ∨ v=«rav» ∧ (¬fruit ∨ layer ∧ graft)

theorem criterion (f l g : Prop) :
    test «rav» f l g ∧ ¬test «rabbi-yose-b-chalafta» f l g ↔ f ∧ l ∧ g := by
  simp [test,«rabbi-yose-b-chalafta»,«rav»] at * <;> grind

theorem boundary (f l : Prop) :
    (∀ g : Prop, test «rabbi-yose-b-chalafta» f l g ↔ test «rav» f l g) ↔ ¬f ∨ ¬l := by
  constructor
  · intro h
    have q := h True
    simp [test,«rabbi-yose-b-chalafta»,«rav»] at q <;> grind
  · intro h g
    simp [test,«rabbi-yose-b-chalafta»,«rav»] <;> grind

end Talmud.OrlahPlantingStages
