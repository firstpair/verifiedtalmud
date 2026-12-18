import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.LuminousRanks
open Catalog
set_option autoImplicit false

def fits (speaker : Person) (admitted free : Nat) :=
  (speaker = «abaye» ∧ 36 ≤ admitted) ∨ (speaker = «shimon-bar-yochai» ∧ free = 2)

def attribution11 : List String := ["אמר", "אביי", "לא", "פחות", "עלמא", "מתלתין", "ושיתא", "צדיקי", "דמקבלי", "אפי", "שכינה", "בכל", "דרא", "שנאמר", "אשרי", "כל", "חוכי", "לו", "לו", "בגימטריא", "תלתין", "ושיתא", "הוו", "איני", "והאמר", "רבא", "דרא", "דקמי", "קודשא", "בריך", "הוא", "תמני", "סרי", "אלפי", "[פרסא]", "הואי", "שנאמר", "(יחזקאל", "מח,", "לה)", "סביב", "שמנה", "עשר", "אלף", "לא", "קשיא", "הא", "דמסתכלי", "באיספקלריא", "המאירה", "הא", "דמסתכלי", "באיספקלריא", "שאינה", "מאירה"]
def attribution12 : List String := ["ומי", "נפישי", "כולי", "האי", "והאמר", "חזקיה", "א\"ר", "ירמיה", "משום", "רשב\"י", "ראיתי", "בני", "עלייה", "והן", "מועטין", "אם", "אלף", "הם", "אני", "ובני", "מהם", "אם", "מאה", "הם", "אני", "ובני", "מהם", "אם", "שנים", "הם", "אני", "ובני", "הם"]

def participant (p : Person) : Bool :=
  if p = «rava» then decide ((attribution11.drop 25).take 1 = ["רבא"]) else
  if p = «ezekiel» then decide ((attribution11.drop 37).take 3 = ["(יחזקאל", "מח,", "לה)"]) else
  if p = «hizkiyah-b-hiyya» then decide ((attribution12.drop 5).take 1 = ["חזקיה"]) else
  if p = «rabbi-yirmeyah» then decide ((attribution12.drop 7).take 1 = ["ירמיה"]) else
  false

theorem different (a b : Nat) (x : fits «abaye» a b) (y : fits «shimon-bar-yochai» a b) : (participant «rava» = true ∧
     participant «ezekiel» = true ∧
     participant «hizkiyah-b-hiyya» = true ∧
     participant «rabbi-yirmeyah» = true) ∧
    (b+34 ≤ a) := by
  refine ⟨by decide, ?_⟩
  have distinct : «abaye» ≠ «shimon-bar-yochai» := by decide
  unfold fits at *
  grind

theorem realize (n : Nat) :
    (participant «rava» = true ∧
     participant «ezekiel» = true ∧
     participant «hizkiyah-b-hiyya» = true ∧
     participant «rabbi-yirmeyah» = true) ∧
    (fits «abaye» (36+n) 2 ∧ fits «shimon-bar-yochai» (36+n) 2 ∧ ¬fits «shimon-bar-yochai» (36+n) (36+n)) := by
  refine ⟨by decide, ?_⟩
  have distinct : «abaye» ≠ «shimon-bar-yochai» := by decide
  unfold fits at *
  grind

end Talmud.LuminousRanks
