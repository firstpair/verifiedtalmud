import VerifiedTalmud.Catalog
/-! 9a:13. The flags mark that the betrothal deed was written not for her sake and that betrothal is compared to divorce. If both, it would be invalid like such a bill of divorce. The flags mark that both use a document and that the verses link entering marriage to leaving it. The comparison stands only with both. -/
namespace Talmud.BetrothalDeedNotWrittenForHer
open Catalog

def words : List String := ["בעי", "ר'", "שמעון", "בן", "לקיש", "שטר", "אירוסין", "שכתבו", "שלא", "לשמה", "מהו", "הויות", "ליציאות", "מקשינן", "מה"]

abbrev invalidIfCompared (notForHer compared : Bool) : Bool := notForHer && compared
abbrev compareToDivorce (bothDocuments versesLinked : Bool) : Bool := bothDocuments && versesLinked

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 2).take 3 = ["שמעון", "בן", "לקיש"]) else
  false

theorem textualCase (n c : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 5).take 6 = ["שטר", "אירוסין", "שכתבו", "שלא", "לשמה", "מהו"]) ∧
    (invalidIfCompared n c = true ↔ n = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases c <;> decide

theorem consequence (d v : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 11).take 3 = ["הויות", "ליציאות", "מקשינן"]) ∧
    (compareToDivorce d v = true ↔ d = true ∧ v = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases v <;> decide

end Talmud.BetrothalDeedNotWrittenForHer
