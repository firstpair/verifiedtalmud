import VerifiedTalmud.Catalog
/-! 85b:20–21. Isolate the use requirement. The initial objection would defeat it independently of any proposed standard for ordinary use. Assume the clarified cases involve use. Leave both ordinary-use judgments independent and unresolved. -/
namespace Talmud.YirmeyasTwoUnresolvedUses
open Catalog

def paragraph20 : List String := ["בעי", "ר'", "ירמיה", "גנבו", "ומכרו", "ישן", "מהו", "מכר", "אשה", "לעוברה", "מהו", "יש", "דרך", "עימור", "בכך", "או", "אין", "דרך", "עימור", "בכך"]
def paragraph21 : List String := ["ותיפוק", "ליה", "דליכא", "עימור", "כלל", "לא", "צריכא", "ישן", "דזגא", "עליה", "אשה", "דאוקמא", "באפי", "זיקא", "דרך", "עימור", "בכך", "או", "אין", "דרך", "עימור", "בכך", "מאי", "תיקו"]

def words : List String := paragraph20 ++ paragraph21
abbrev meetsTest (useOccurred ordinary : Bool) := useOccurred && ordinary
abbrev readings (sleeping pregnant : Bool) := (meetsTest true sleeping, meetsTest true pregnant)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 1).take 2 = ["ר'", "ירמיה"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 0).take 3 = ["בעי", "ר'", "ירמיה"] ∧
     (words.drop 20).take 5 = ["ותיפוק", "ליה", "דליכא", "עימור", "כלל"]) ∧
    (meetsTest false o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 34).take 10 = ["דרך", "עימור", "בכך", "או", "אין", "דרך", "עימור", "בכך", "מאי", "תיקו"]) ∧
    ((readings s true).1 = (readings s false).1 ∧ (readings s true).2 ≠ (readings s false).2) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.YirmeyasTwoUnresolvedUses
