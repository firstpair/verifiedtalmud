import VerifiedTalmud.Catalog
/-! 26a:1–2. Use Abaye’s resolution at Modi’im only. True indicates travel inward. Restrict the implication to the directions actually enumerated, excluding the reverse mixed case. -/
namespace Talmud.OppositeDirectionsAtModiim
open Catalog

def paragraph1 : List String := ["או", "שניהן", "יוצאין", "כלחוץ"]
def paragraph2 : List String := ["אמר", "אביי", "אף", "אנן", "נמי", "תנינא", "הקדר", "שמכר", "את", "הקדירות", "ונכנס", "לפנים", "מן", "המודיעים", "טעמא", "דלפנים", "מן", "המודיעים", "הא", "מודיעים", "גופה", "לא", "מהימן", "אימא", "סיפא", "יצא", "אינו", "נאמן", "הא", "מודיעים", "גופה", "נאמן", "אלא", "לאו", "ש\"מ", "כאן", "בקדר", "יוצא", "וחבר", "נכנס", "כאן", "בששניהן", "יוצאין", "או", "שניהן", "נכנסין", "שמע", "מינה"]

def words : List String := paragraph1 ++ paragraph2
abbrev trusted (potterIn buyerIn : Bool) := !potterIn && buyerIn

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 5).take 1 = ["אביי"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 0).take 4 = ["או", "שניהן", "יוצאין", "כלחוץ"] ∧
     (words.drop 4).take 6 = ["אמר", "אביי", "אף", "אנן", "נמי", "תנינא"] ∧
     (words.drop 22).take 5 = ["הא", "מודיעים", "גופה", "לא", "מהימן"]) ∧
    (trusted d d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (p b : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 32).take 4 = ["הא", "מודיעים", "גופה", "נאמן"] ∧
     (words.drop 39).take 5 = ["כאן", "בקדר", "יוצא", "וחבר", "נכנס"] ∧
     (words.drop 44).take 6 = ["כאן", "בששניהן", "יוצאין", "או", "שניהן", "נכנסין"]) ∧
    ((p = b ∨ (p = false ∧ b = true)) → (trusted p b = true ↔ p ≠ b)) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases b <;> decide

end Talmud.OppositeDirectionsAtModiim
