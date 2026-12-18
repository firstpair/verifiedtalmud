import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.DedicationTiming
open Catalog
set_option autoImplicit false

def transfer (p : Person) (t a : Prop) := p=«shmuel-(amora)» ∧ (¬t ∨ ¬a)

def attribution11 : List String := ["ההוא", "גברא", "דאחרמינהו", "לנכסיה", "בפומבדיתא", "אתא", "לקמיה", "דרב", "יהודה", "אמר", "ליה", "שקול", "ארבעה", "זוזי", "ואחיל", "עלייהו", "ושדינהו", "בנהרא", "ולישתרו", "לך", "אלמא", "קסבר", "סתם", "חרמים", "לבדק", "הבית"]

def participant (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((attribution11.drop 7).take 2 = ["דרב", "יהודה"]) else
  false

theorem loss (a : Prop) : (participant «rav-yehudah-b-yechezkel» = true) ∧
    ((transfer «shmuel-(amora)» False a ∧ ¬transfer «shmuel-(amora)» True a) ↔ a) := by
  refine ⟨by decide, ?_⟩
  unfold transfer at *
  grind

theorem publicity (t : Prop) : (participant «rav-yehudah-b-yechezkel» = true) ∧
    ((transfer «shmuel-(amora)» t True ∧ transfer «shmuel-(amora)» t False) ↔ ¬t) := by
  refine ⟨by decide, ?_⟩
  unfold transfer at *
  grind

end Talmud.DedicationTiming
