import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.TownBurialSociety
open Catalog

/- SOURCE: Moed Katan 27b:12–13.
MODELING: Compare Rav's general restriction with the exception recognized for ordinary workers when an organized group is present. Restrict the ban to this ground. -/

def initial (p : Person) (death : Prop) (banned : Prop) := p=rav ∧ (banned ↔ death)

def revised (death : Prop) (society : Prop) (banned : Prop) := banned ↔ death ∧ ¬society

def attribution12 : List String := ["ואמר", "רב", "יהודה", "אמר", "רב", "מת", "בעיר", "כל", "בני", "העיר", "אסורין", "בעשיית", "מלאכה"]
def attribution13 : List String := ["רב", "המנונא", "איקלע", "לדרומתא", "שמע", "קול", "שיפורא", "דשכבא", "חזא", "הנך", "אינשי", "דקא", "עבדי", "עבידתא", "אמר", "להו", "ליהוו", "הנך", "אינשי", "בשמתא", "לא", "שכבא", "איכא", "במתא", "אמרו", "ליה", "חבורתא", "איכא", "במתא", "אמר", "להו", "אי", "הכי", "שריא", "לכו"]

def participant (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((attribution12.drop 1).take 2 = ["רב", "יהודה"]) else
  if p = «rav-hamnuna-unspecified-bavli» then decide ((attribution13.drop 0).take 2 = ["רב", "המנונא"]) else
  false

theorem onlyPointOfChange (death : Prop) (society : Prop) (banned : Prop) : (participant «rav-yehudah-b-yechezkel» = true ∧
     participant «rav-hamnuna-unspecified-bavli» = true) ∧
    (initial rav death banned → (¬revised death society banned ↔ death ∧ society)) := by
  refine ⟨by decide, ?_⟩
  unfold initial revised at *
  grind

theorem permissionAsEvidence (death : Prop) (society : Prop) (banned : Prop) : (participant «rav-yehudah-b-yechezkel» = true ∧
     participant «rav-hamnuna-unspecified-bavli» = true) ∧
    (revised death society banned → death → ¬banned → society ∧ ¬initial rav death banned) := by
  refine ⟨by decide, ?_⟩
  unfold initial revised at *
  grind

end Talmud.TownBurialSociety
