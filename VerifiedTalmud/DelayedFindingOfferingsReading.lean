import VerifiedTalmud.Catalog

namespace Talmud.DelayedFindingOfferingsReading
open Catalog

/- SOURCE: Keritot 18a:2.
MODELING: Take the later finding and its supplementary teaching as attributed to Eliezer. Contrast ordinary and conditional offerings within the two stated timings. -/

def cases (p : Person) (immediate : Prop) (fixedOffering : Prop) (pending : Prop) := p=Person.eliezer ∧ ((immediate ∧ fixedOffering ∧ ¬pending) ∨ (¬immediate ∧ ¬fixedOffering ∧ pending))

theorem noTotalExemption (immediate : Prop) (fixedOffering : Prop) (pending : Prop) : cases Person.eliezer immediate fixedOffering pending → (¬fixedOffering ↔ pending) ∧ ¬(fixedOffering ∧ pending) := by
  unfold cases at *
  grind

theorem recoveringTiming (immediate : Prop) (fixedOffering : Prop) (pending : Prop) : cases Person.eliezer immediate fixedOffering pending → ∀ i f, cases Person.eliezer i f pending → (i ↔ immediate) := by
  unfold cases at *
  grind

end Talmud.DelayedFindingOfferingsReading
