import VerifiedTalmud.Catalog
/-! 20a:3. The question attaches the thirty-day credit to the last case. The flag tracks what this sentence establishes for the disputed case. The translation identifies Rava as respondent. His reading attaches the statement to the first clause where mourning began before the Festival. -/
namespace Talmud.WhichClauseCountsTheFestival
open Catalog

def words : List String := ["מאי", "לאו", "אסיפא", "לא", "ארישא"]

abbrev counts735 (lastClause during : Bool) := lastClause == during

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 3).take 2 = ["לא", "ארישא"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 3 = ["מאי", "לאו", "אסיפא"]) ∧
    (counts735 l true = true ↔ l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (d : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 3).take 2 = ["לא", "ארישא"]) ∧
    (counts735 false d = true ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.WhichClauseCountsTheFestival
