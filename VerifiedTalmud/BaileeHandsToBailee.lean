import VerifiedTalmud.Catalog
/-! 36a:8–10. The second flag marks a transfer to a bailee of a higher grade. The owner may say that he does not want his deposit in another’s hands. -/
namespace Talmud.BaileeHandsToBailee
open Catalog

def paragraph8 : List String := ["אתמר", "שומר", "שמסר", "לשומר", "רב", "אמר", "פטור", "ור'", "יוחנן", "אמר", "חייב"]
def paragraph9 : List String := ["אמר", "אביי", "לטעמיה", "דרב", "לא", "מבעיא", "שומר", "חנם", "שמסר", "לשומר", "שכר", "דעלויי", "עלייה", "לשמירתו", "אלא", "אפילו", "שומר", "שכר", "שמסר", "לשומר", "חנם", "דגרועי", "גרעה", "לשמירתו", "פטור", "מאי", "טעמא", "דהא", "מסרה", "לבן", "דעת"]
def paragraph10 : List String := ["ולטעמיה", "דר'", "יוחנן", "לא", "מיבעיא", "שומר", "שכר", "שמסר", "לשומר", "חנם", "דגרועי", "גרעה", "לשמירתו", "אלא", "אפי'", "ש\"ח", "שמסר", "לשומר", "שכר", "דעלויי", "עלייה", "לשמירתו", "חייב", "דא\"ל", "אין", "רצוני", "שיהא", "פקדוני", "ביד", "אחר"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev liable (followsYohanan upgraded : Bool) := followsYohanan

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 4).take 3 = ["רב", "אמר", "פטור"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 8).take 3 = ["יוחנן", "אמר", "חייב"]) else
  if p = «abaye» then decide ((words.drop 12).take 1 = ["אביי"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 27).take 9 = ["שומר", "שכר", "שמסר", "לשומר", "חנם", "דגרועי", "גרעה", "לשמירתו", "פטור"]) ∧
    (liable false u = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (u : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 66).take 6 = ["אין", "רצוני", "שיהא", "פקדוני", "ביד", "אחר"]) ∧
    (liable true u = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.BaileeHandsToBailee
