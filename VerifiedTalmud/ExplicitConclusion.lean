import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.ExplicitConclusion
open Catalog
set_option autoImplicit false

def ruling (p : Person) (g r : Prop) := p=«rav» ∧ (g → r)

def attribution9 : List String := ["ומתני", "ליה", "רב", "חייא", "בר", "אשי", "לחייא", "בר", "רב", "קמיה", "דרב", "אחד", "עני", "ואחד", "עשיר", "ואמר", "ליה", "רב", "סיים", "בה", "נמי", "הלכה", "כרבי", "יהודה"]
def attribution10 : List String := ["תרתי", "למה", "לי", "והא", "אמרת", "ר\"מ", "ורבי", "יהודה", "הלכה", "כרבי", "יהודה"]

def participant (p : Person) : Bool :=
  if p = «rav-chiya-b-ashi» then decide ((attribution9.drop 2).take 4 = ["רב", "חייא", "בר", "אשי"]) else
  if p = «rabbi-meir» then decide ((attribution10.drop 3).take 3 = ["והא", "אמרת", "ר\"מ"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((attribution10.drop 8).take 3 = ["הלכה", "כרבי", "יהודה"]) else
  false

theorem localOnly (g : Prop) : (participant «rav-chiya-b-ashi» = true ∧
     participant «rabbi-meir» = true ∧
     participant «rabbi-yehudah-b-ilai» = true) ∧
    (ruling «rav» g True ∧ ruling «rav» False True) := by
  refine ⟨by decide, ?_⟩
  unfold ruling at *
  grind

theorem test (g r : Prop) (h : ruling «rav» g r) (x : ¬r) : (participant «rav-chiya-b-ashi» = true ∧
     participant «rabbi-meir» = true ∧
     participant «rabbi-yehudah-b-ilai» = true) ∧
    (¬g ∧ ¬ruling «rav» True r) := by
  refine ⟨by decide, ?_⟩
  unfold ruling at *
  grind

end Talmud.ExplicitConclusion
