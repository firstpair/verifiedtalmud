import VerifiedTalmud.Catalog
/-! 72a:5. The flags record the husband’s instruction to the scribe and to the witnesses. Either missing instruction suffices, even when writing and signing were done for her sake. -/
namespace Talmud.HusbandVoiceRequired
open Catalog

def words : List String := ["תניא", "כוותיה", "דרב", "אשי", "כתב", "סופר", "לשמה", "וחתמו", "עדים", "לשמה", "אע\"פ", "שכתבוהו", "וחתמוהו", "ונתנוהו", "לו", "ונתנו", "לה", "הרי", "הגט", "בטל", "עד", "שישמעו", "קולו", "שיאמר", "לסופר", "כתוב", "ולעדים", "חתומו"]

abbrev valid (toScribe toWitnesses : Bool) := toScribe && toWitnesses

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 3).take 1 = ["אשי"]) else
  false

theorem textualCase (s w : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 20).take 8 = ["עד", "שישמעו", "קולו", "שיאמר", "לסופר", "כתוב", "ולעדים", "חתומו"]) ∧
    (valid s w = true ↔ s = true ∧ w = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases w <;> decide

theorem consequence (s w : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 17).take 3 = ["הרי", "הגט", "בטל"]) ∧
    (valid s w = false ↔ s = false ∨ w = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases w <;> decide

end Talmud.HusbandVoiceRequired
