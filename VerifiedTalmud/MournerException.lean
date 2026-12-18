import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.MournerException
open Catalog
set_option autoImplicit false

def applies (p : Person) (t e : Prop) := p=«rav» ∧ (¬t ∨ e)

def attribution4 : List String := ["גופא", "א\"ר", "אבא", "בר", "זבדא", "אמר", "רב", "אבל", "חייב", "בכל", "מצות", "האמורות", "בתורה", "חוץ", "מתפילין", "שהרי", "נאמר", "בהן", "פאר", "מדאמר", "ליה", "רחמנא", "ליחזקאל", "(יחזקאל", "כד,", "יז)", "פארך", "חבוש", "עליך", "וגו'", "את", "הוא", "דמיחייבת", "אבל", "כ\"ע", "פטירי"]

def participant (p : Person) : Bool :=
  if p = «rebbi-abba-b-zavida» then decide ((attribution4.drop 2).take 3 = ["אבא", "בר", "זבדא"]) else
  if p = «ezekiel» then decide ((attribution4.drop 22).take 1 = ["ליחזקאל"]) else
  false

theorem exception (t : Prop) : (participant «rebbi-abba-b-zavida» = true ∧
     participant «ezekiel» = true) ∧
    ((applies «rav» t True ∧ ¬ applies «rav» t False) ↔ t) := by
  refine ⟨by decide, ?_⟩
  unfold applies at *
  grind

theorem regular (t e : Prop) (x : ¬ applies «rav» t e) : (participant «rebbi-abba-b-zavida» = true ∧
     participant «ezekiel» = true) ∧
    (t ∧ ¬e ∧ applies «rav» (¬t) e) := by
  refine ⟨by decide, ?_⟩
  unfold applies at *
  grind

end Talmud.MournerException
