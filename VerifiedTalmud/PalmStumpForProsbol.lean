import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 37a:6. He transferred to him a palm stump, giving him land. The first flag marks the declaration, the second an extra deed; the declaration suffices. -/
namespace Talmud.PalmStumpForProsbol
open Catalog

def words : List String := ["רב", "אשי", "מקני", "ליה", "גידמא", "דדיקלא", "וכתב", "עליה", "פרוסבול", "רבנן", "דבי", "רב", "אשי", "מסרי", "מילייהו", "להדדי", "רבי", "יונתן", "מסר", "מילי", "לר'", "חייא", "בר", "אבא", "אמר", "ליה", "צריכנא", "מידי", "אחרינא", "אמר", "ליה", "לא", "צריכת"]

abbrev prosbolValid (borrowerHasLand writtenBeforeCourt : Bool) := borrowerHasLand && writtenBeforeCourt
abbrev sufficient (declaredBeforeSages extraDeed : Bool) := declaredBeforeSages || extraDeed

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 0).take 2 = ["רב", "אשי"]) else
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 20).take 4 = ["לר'", "חייא", "בר", "אבא"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-yonatan-prosbol» then decide ((words.drop 16).take 2 = ["רבי", "יונתן"]) else
  false

theorem textualCase  :
    (participant «rabbi-yonatan-prosbol» = true) ∧
    ((inPassage «rav-ashi» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     (words.drop 2).take 7 = ["מקני", "ליה", "גידמא", "דדיקלא", "וכתב", "עליה", "פרוסבול"]) ∧
    (prosbolValid true true = true ∧ prosbolValid false true = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (e : Bool) :
    (participant «rabbi-yonatan-prosbol» = true) ∧
    ((inPassage «rav-ashi» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     (words.drop 26).take 7 = ["צריכנא", "מידי", "אחרינא", "אמר", "ליה", "לא", "צריכת"]) ∧
    (sufficient true e = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.PalmStumpForProsbol
