import VerifiedTalmud.Catalog
/-! 11a:9. They wished to eulogize him as pious and humble; a pious man not executed by the government would be so eulogized. The first flag says he was executed by the government, the second that he was pious. Those executed by the government are not eulogized. -/
namespace Talmud.NoEulogyForThoseExecutedByTheGovernment
open Catalog

def words : List String := ["ועל", "יהודה", "בן", "בבא", "בקשו", "לומר", "כן", "אלא", "שנטרפה", "שעה", "שאין", "מספידין", "על", "הרוגי", "מלכות"]

abbrev eulogized (executedByGovernment pious : Bool) : Bool := pious && !executedByGovernment
abbrev subject : Person := «rabbi-yehudah-b-bava»

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-bava» then decide ((words.drop 0).take 4 = ["ועל", "יהודה", "בן", "בבא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-bava» = true ∧
     (words.drop 0).take 7 = ["ועל", "יהודה", "בן", "בבא", "בקשו", "לומר", "כן"]) ∧
    (subject = «rabbi-yehudah-b-bava» ∧ eulogized false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-yehudah-b-bava» = true ∧
     (words.drop 10).take 5 = ["שאין", "מספידין", "על", "הרוגי", "מלכות"]) ∧
    (eulogized true p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.NoEulogyForThoseExecutedByTheGovernment
