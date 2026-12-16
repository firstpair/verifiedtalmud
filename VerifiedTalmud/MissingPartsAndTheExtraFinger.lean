import VerifiedTalmud.Catalog
/-! 24b:20–21. The flags denote a dried wing, severed leg and removed eye. Any one suffices for this exclusion. Ḥiyya bar Ashi reports Rav’s emancipation ruling, completed on 25a. Rav Huna qualifies it by requiring alignment with the other fingers. -/
namespace Talmud.MissingPartsAndTheExtraFinger
open Catalog

def paragraph20 : List String := ["יכול", "יבשה", "גפה", "נקטעה", "רגלה", "נחטטה", "עינה", "ת\"ל", "מן", "העוף", "ולא", "כל", "העוף"]
def paragraph21 : List String := ["א\"ר", "חייא", "בר", "אשי", "אמר", "רב", "היתה", "לו"]

def words : List String := paragraph20 ++ paragraph21
abbrev excluded226 (wing leg eye : Bool) := wing || leg || eye
abbrev release226 (aligned lost : Bool) := aligned && lost

def inPassage (p : Person) : Bool :=
  if p = «rav-chiya-b-ashi» then decide ((words.drop 14).take 3 = ["חייא", "בר", "אשי"]) else
  if p = «rav» then decide ((words.drop 18).take 1 = ["רב"]) else
  false

theorem textualCase (w l e : Bool) :
    (inPassage «rav-chiya-b-ashi» = true ∧
     inPassage «rav» = true ∧
     (words.drop 0).take 7 = ["יכול", "יבשה", "גפה", "נקטעה", "רגלה", "נחטטה", "עינה"] ∧
     (words.drop 8).take 5 = ["מן", "העוף", "ולא", "כל", "העוף"]) ∧
    (excluded226 w l e = false ↔ w = false ∧ l = false ∧ e = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases l <;> cases e <;> decide

theorem consequence (a : Bool) :
    (inPassage «rav-chiya-b-ashi» = true ∧
     inPassage «rav» = true ∧
     (words.drop 14).take 7 = ["חייא", "בר", "אשי", "אמר", "רב", "היתה", "לו"]) ∧
    (release226 a true = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.MissingPartsAndTheExtraFinger
