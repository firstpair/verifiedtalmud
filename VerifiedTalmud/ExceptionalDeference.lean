import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.ExceptionalDeference
open Catalog

/- SOURCE: Eruvin 63a:9–11.
MODELING: Start from Rava's general permission for personal judgment by a scholar. Treat the two answers concerning Rav Aha bar Yaakov as alternative exceptions for deference already raised and extraordinary distinction. Compare these exceptions within this argument only. -/

def ordinary (p : Person) (personal : Prop) := p=rava ∧ personal

def discussion (personal : Prop) (raised : Prop) := personal ∧ ¬raised

def distinction (personal : Prop) (eminent : Prop) := personal ∧ ¬eminent

def attribution9 : List String := ["אמר", "להו", "רב", "אחא", "בר", "תחליפא", "לא", "ליחוש", "ליה", "לסבא", "אמר", "להו", "ר\"א", "מהגרוניא", "הכי", "אמר", "רבא", "צורבא", "מרבנן", "חזי", "לנפשיה", "חזי", "ואיעניש", "רבי", "אלעזר", "מהגרוניא"]
def attribution11 : List String := ["ואי", "בעית", "אימא", "שאני", "רב", "אחא", "בר", "יעקב", "דמופלג"]

def participant (p : Person) : Bool :=
  if p = «rav-aha-b-tahlifa» then decide ((attribution9.drop 2).take 4 = ["רב", "אחא", "בר", "תחליפא"]) else
  if p = «rabbi-elazar-of-hagronya» then decide ((attribution9.drop 23).take 3 = ["רבי", "אלעזר", "מהגרוניא"]) else
  if p = «rav-aha-b-yaakov» then decide ((attribution11.drop 4).take 4 = ["רב", "אחא", "בר", "יעקב"]) else
  false

theorem separatingContexts (personal : Prop) (raised : Prop) (eminent : Prop) : (participant «rav-aha-b-tahlifa» = true ∧
     participant «rabbi-elazar-of-hagronya» = true ∧
     participant «rav-aha-b-yaakov» = true) ∧
    (ordinary rava personal → (¬(discussion personal raised ↔ distinction personal eminent) ↔ (raised ↔ ¬eminent))) := by
  refine ⟨by decide, ?_⟩
  unfold ordinary discussion distinction at *
  grind

theorem commonException (personal : Prop) (raised : Prop) (eminent : Prop) : (participant «rav-aha-b-tahlifa» = true ∧
     participant «rabbi-elazar-of-hagronya» = true ∧
     participant «rav-aha-b-yaakov» = true) ∧
    (ordinary rava personal ∧ ¬discussion personal raised ∧ ¬distinction personal eminent ↔ personal ∧ raised ∧ eminent) := by
  refine ⟨by decide, ?_⟩
  unfold ordinary discussion distinction at *
  grind

end Talmud.ExceptionalDeference
