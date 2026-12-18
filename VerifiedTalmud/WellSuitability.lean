import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.WellSuitability
open Catalog
set_option autoImplicit false

def allowed (p : Person) (h a w : Prop) := p=«shmuel-(amora)» ∧ (h ∧ (a ∨ w))

def attribution2 : List String := ["איני", "והאמר", "רב", "יצחק", "אמר", "רב", "יהודה", "אמר", "שמואל", "לא", "הותרו", "פסי", "ביראות", "אלא", "לבאר", "מים", "חיים", "בלבד", "ואי", "לבהמה", "מה", "לי", "חיים", "מה", "לי", "מכונסין", "בעינן", "מידי", "דחזי", "לאדם"]

def participant (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((attribution2.drop 2).take 2 = ["רב", "יצחק"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((attribution2.drop 5).take 2 = ["רב", "יהודה"]) else
  false

theorem width (h a : Prop) : (participant «rabbi-yitzhak» = true ∧
     participant «rav-yehudah-b-yechezkel» = true) ∧
    ((allowed «shmuel-(amora)» h a True ∧ ¬ allowed «shmuel-(amora)» h a False) ↔ h ∧ ¬a) := by
  refine ⟨by decide, ?_⟩
  unfold allowed at *
  grind

theorem animal (h w : Prop) : (participant «rabbi-yitzhak» = true ∧
     participant «rav-yehudah-b-yechezkel» = true) ∧
    ((allowed «shmuel-(amora)» h True w ∧ ¬ allowed «shmuel-(amora)» h False w) ↔ h ∧ ¬w) := by
  refine ⟨by decide, ?_⟩
  unfold allowed at *
  grind

end Talmud.WellSuitability
