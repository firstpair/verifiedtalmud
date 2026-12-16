import VerifiedTalmud.Catalog
/-! 26b:6–7. On the reading about Hezekiah and his company the question concerns the designation of the righteous. The first citation is from Samuel and the alternative from Isaiah. The names index the books cited. The two sources are distinct even though they address the same question. The choice of citation does not establish either interpretation independently. -/
namespace Talmud.TwoCitationsForTheFoundationsReading
open Catalog

def paragraph6 : List String := ["אלא", "למ\"ד", "חזקיה", "וסיעתו", "היכא", "אשכחן", "צדיקי", "דאיקרו", "שתות"]
def paragraph7 : List String := ["דכתיב", "(שמואל", "א", "ב,", "ח)", "כי", "לה'", "מצוקי", "ארץ", "וישת", "עליהם", "תבל", "ואיבעית", "אימא", "מהכא", "(ישעיהו", "כח,", "כט)", "הפליא", "עצה", "הגדיל", "תושיה"]

def words : List String := paragraph6 ++ paragraph7
abbrev offered108 (second : Bool) := if second then «isaiah» else «samuel-(prophet)»

def inPassage (p : Person) : Bool :=
  if p = «hezekiah» then decide ((words.drop 2).take 1 = ["חזקיה"]) else
  if p = «samuel-(prophet)» then decide ((words.drop 10).take 1 = ["(שמואל"]) else
  if p = «isaiah» then decide ((words.drop 24).take 1 = ["(ישעיהו"]) else
  false

theorem textualCase  :
    (inPassage «hezekiah» = true ∧
     inPassage «samuel-(prophet)» = true ∧
     inPassage «isaiah» = true ∧
     (words.drop 2).take 2 = ["חזקיה", "וסיעתו"] ∧
     (words.drop 4).take 5 = ["היכא", "אשכחן", "צדיקי", "דאיקרו", "שתות"] ∧
     (words.drop 9).take 5 = ["דכתיב", "(שמואל", "א", "ב,", "ח)"] ∧
     (words.drop 21).take 6 = ["ואיבעית", "אימא", "מהכא", "(ישעיהו", "כח,", "כט)"]) ∧
    (offered108 false = «samuel-(prophet)» ∧ offered108 true = «isaiah») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (inPassage «hezekiah» = true ∧
     inPassage «samuel-(prophet)» = true ∧
     inPassage «isaiah» = true ∧
     (words.drop 14).take 7 = ["כי", "לה'", "מצוקי", "ארץ", "וישת", "עליהם", "תבל"] ∧
     (words.drop 21).take 3 = ["ואיבעית", "אימא", "מהכא"] ∧
     (words.drop 27).take 4 = ["הפליא", "עצה", "הגדיל", "תושיה"]) ∧
    (offered108 a = offered108 b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.TwoCitationsForTheFoundationsReading
