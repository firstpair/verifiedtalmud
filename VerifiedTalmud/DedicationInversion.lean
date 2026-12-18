import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.DedicationInversion
open Catalog

/- SOURCE: Arakhin 29a:9–10.
MODELING: Compare Rav’s attribution with the audience’s reversed version. Each flag says whether the named individual rather than the collective carries the selected result in that version. -/

def inversion (p : Person) (usualIndividual : Prop) (ravIndividual : Prop) := p=rav ∧ (usualIndividual ↔ ¬ravIndividual)

def attribution9 : List String := ["אמר", "רב", "הלכה", "כרבי", "יהודה", "בן", "בתירא", "ורב", "שביק", "רבנן", "ועביד", "כרבי", "יהודה", "בן", "בתירא", "ברייתא", "איפכא", "תניא", "שביק", "מתני'", "ועביד", "כברייתא", "רב", "מתני'", "נמי", "איפכא", "תני"]

def participant (p : Person) : Bool :=
  if p = «yehuda-ben-beteira-unspecified» then decide ((attribution9.drop 2).take 5 = ["הלכה", "כרבי", "יהודה", "בן", "בתירא"]) else
  false

theorem majorityReconciliation (usualIndividual : Prop) (ravIndividual : Prop) : (participant «yehuda-ben-beteira-unspecified» = true) ∧
    (inversion rav usualIndividual ravIndividual → (¬ravIndividual ↔ usualIndividual)) := by
  refine ⟨by decide, ?_⟩
  unfold inversion at *
  grind

theorem noFixedAttribution (usualIndividual : Prop) (ravIndividual : Prop) : (participant «yehuda-ben-beteira-unspecified» = true) ∧
    (inversion rav usualIndividual ravIndividual → ¬(usualIndividual ↔ ravIndividual)) := by
  refine ⟨by decide, ?_⟩
  unfold inversion at *
  grind

end Talmud.DedicationInversion
