import VerifiedTalmud.Catalog
/-! 17b:4–5. The first flag marks such a field; all agree there. There Abaye permits and Rava forbids. -/
namespace Talmud.DiggingBesideTheBoundary
open Catalog

def paragraph4 : List String := ["איתמר", "הבא", "לסמוך", "בצד", "המצר", "אביי", "אמר", "סומך", "ורבא", "אמר", "אינו", "סומך", "בשדה", "העשויה", "לבורות", "דברי", "הכל", "אינו", "סומך", "כי", "פליגי", "בשדה", "שאינה", "עשויה", "לבורות"]
def paragraph5 : List String := ["אביי", "אמר", "סומך", "דהא", "אינה", "עשויה", "לבורות", "רבא", "אמר", "אינו", "סומך", "דאמר", "ליה", "כי", "היכי", "דאת", "אימלכת", "וחפרת", "אנא", "נמי", "ממלכנא", "וחפרנא"]

def words : List String := paragraph4 ++ paragraph5
abbrev mayAdjoin (fieldForPits followAbaye : Bool) := !fieldForPits && followAbaye

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 5).take 3 = ["אביי", "אמר", "סומך"]) else
  if p = «rava» then decide ((words.drop 8).take 4 = ["ורבא", "אמר", "אינו", "סומך"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 12).take 7 = ["בשדה", "העשויה", "לבורות", "דברי", "הכל", "אינו", "סומך"]) ∧
    (mayAdjoin true v = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (v : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 25).take 7 = ["אביי", "אמר", "סומך", "דהא", "אינה", "עשויה", "לבורות"]) ∧
    (mayAdjoin false v = v) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.DiggingBesideTheBoundary
