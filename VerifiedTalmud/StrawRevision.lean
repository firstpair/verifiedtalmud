import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.StrawRevision
open Catalog
set_option autoImplicit false

def scatter (p : Person) (s l b : Prop) := p=«rava» ∧ (¬s ∧ ¬l ∧ b)

def attribution12 : List String := ["דרש", "רבא", "חצר", "שנתקלקלה", "במימי", "גשמים", "מביא", "תבן", "ומרדה", "בה", "אמר", "ליה", "רב", "פפא", "לרבא", "והתניא", "כשהוא", "מרדה", "אינו", "מרדה", "לא", "בסל", "ולא", "בקופה", "אלא", "בשולי", "קופה"]
def attribution13 : List String := ["הדר", "אוקים", "רבא", "אמורא", "עליה", "ודרש", "דברים", "שאמרתי", "לפניכם", "טעות", "הן", "בידי", "ברם", "כך", "אמרו", "משום", "רבי", "אליעזר", "וכשהוא", "מרדה", "אינו", "מרדה", "לא", "בסל", "ולא", "בקופה", "אלא", "בשולי", "קופה:"]

def participant (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((attribution12.drop 12).take 2 = ["רב", "פפא"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((attribution13.drop 16).take 2 = ["רבי", "אליעזר"]) else
  false

theorem ordinary (s l b : Prop) (x : scatter «rava» s l b) : (participant «rav-pappa» = true ∧
     participant «rabbi-eliezer-b-hyrcanus» = true) ∧
    (b ∧ ¬scatter «rava» True l b ∧ ¬scatter «rava» s True b) := by
  refine ⟨by decide, ?_⟩
  unfold scatter at *
  grind

theorem repair (s l b : Prop) (x : ¬scatter «rava» s l b) : (participant «rav-pappa» = true ∧
     participant «rabbi-eliezer-b-hyrcanus» = true) ∧
    (scatter «rava» s l True ↔ ¬s ∧ ¬l ∧ ¬b) := by
  refine ⟨by decide, ?_⟩
  unfold scatter at *
  grind

end Talmud.StrawRevision
