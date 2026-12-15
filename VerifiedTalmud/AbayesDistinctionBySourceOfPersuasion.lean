import VerifiedTalmud.Catalog
/-! 61b:8. Use the aligned account. Abaye allows reconsideration in this case and requires actual worship. For the externally persuaded case the declaration already suffices. Hold all other conditions fixed. -/
namespace Talmud.AbayesDistinctionBySourceOfPersuasion
open Catalog

def words : List String := ["אלא", "אמר", "אביי", "כאן", "בניסת", "מפי", "עצמו", "כאן", "בניסת", "מפי", "אחרים", "מפי", "עצמו", "מימלך", "מפי", "אחרים", "גריר", "בתרייהו"]

abbrev liable (others declaration act : Bool) := act || (others && declaration)

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 2 = ["אמר", "אביי"]) else
  false

theorem textualCase (d a : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 3).take 4 = ["כאן", "בניסת", "מפי", "עצמו"] ∧
     (words.drop 11).take 3 = ["מפי", "עצמו", "מימלך"]) ∧
    (liable false d a = a) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases a <;> decide

theorem consequence (d a : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 14).take 4 = ["מפי", "אחרים", "גריר", "בתרייהו"]) ∧
    ((liable true d a ≠ liable false d a) ↔ d = true ∧ a = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases a <;> decide

end Talmud.AbayesDistinctionBySourceOfPersuasion
