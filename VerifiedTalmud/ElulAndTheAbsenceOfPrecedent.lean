import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 19b:5–7. Hanina bar Kahana reports Rav. The parallel at 32a spells the name חנינא. The answer explains the reported absence of a full Elul by absence of need. The answer allows the extra day when necessary. The discussion accepts disruption at New Year to protect the remaining festivals. -/
namespace Talmud.ElulAndTheAbsenceOfPrecedent
open Catalog

def paragraph5 : List String := ["וכי", "תימא", "דלמא", "עברוה", "לאלול", "והאמר", "רבי", "חיננא", "בר", "כהנא", "א\"ר", "מימות", "עזרא", "ואילך", "לא", "מצינו", "אלול", "מעובר"]
def paragraph6 : List String := ["לא", "מצינו", "דלא", "איצטריך", "הא", "איצטריך", "מעברינן", "ליה"]
def paragraph7 : List String := ["הא", "מיקלקל", "ר\"ה", "מוטב", "תיקלקל", "ראש", "השנה", "ולא", "יתקלקלו", "כולהו", "מועדות"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev elul115 (need : Bool) := if need then 30 else 29

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hanina-b-kahana» then decide ((words.drop 6).take 4 = ["רבי", "חיננא", "בר", "כהנא"]) else
  if p = «rav» then decide ((words.drop 10).take 1 = ["א\"ר"]) else
  if p = «ezra» then decide ((words.drop 12).take 1 = ["עזרא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-hanina-b-kahana» = true ∧
     inPassage «rav» = true ∧
     inPassage «ezra» = true ∧
     (words.drop 6).take 12 = ["רבי", "חיננא", "בר", "כהנא", "א\"ר", "מימות", "עזרא", "ואילך", "לא", "מצינו", "אלול", "מעובר"] ∧
     (words.drop 18).take 4 = ["לא", "מצינו", "דלא", "איצטריך"]) ∧
    (elul115 false = 29) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Bool) :
    (inPassage «rabbi-hanina-b-kahana» = true ∧
     inPassage «rav» = true ∧
     inPassage «ezra» = true ∧
     (words.drop 22).take 4 = ["הא", "איצטריך", "מעברינן", "ליה"] ∧
     (words.drop 29).take 8 = ["מוטב", "תיקלקל", "ראש", "השנה", "ולא", "יתקלקלו", "כולהו", "מועדות"]) ∧
    (elul115 n = 30 ↔ n = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.ElulAndTheAbsenceOfPrecedent
