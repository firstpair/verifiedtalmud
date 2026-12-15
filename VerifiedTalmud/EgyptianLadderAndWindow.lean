import VerifiedTalmud.Catalog
/-! 59a:6–7. The number is rungs: a ladder without four rungs is Egyptian and gives no acquired privilege. First flag: Rabbi Yehuda disputes the definition; second: the ladder is disputed. The mishna explains the window because Rabbi Yehuda disagrees about it in the last clause. -/
namespace Talmud.EgyptianLadderAndWindow
open Catalog

def paragraph6 : List String := ["סולם", "המצרי", "אין", "לו", "חזקה:", "היכי", "דמי", "סולם", "המצרי", "אמרי", "דבי", "ר'", "ינאי", "כל", "שאין", "לו", "ארבעה", "חווקין:"]
def paragraph7 : List String := ["חלון", "המצרית", "אין", "לה", "חזקה", "כו':", "מאי", "שנא", "גבי", "סולם", "דלא", "מפרש", "ומאי", "שנא", "גבי", "חלון", "דמפרש", "משום", "דקא", "בעי", "איפלוגי", "רבי", "יהודה", "בסיפא"]

def words : List String := paragraph6 ++ paragraph7
abbrev noPrivilege (rungs : Nat) : Bool := decide (rungs < 4)
abbrev explainsWindow (yehudaDisputes : Bool) (ladderDisputed : Bool) : Bool := yehudaDisputes && !ladderDisputed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yannai» then decide ((words.drop 12).take 1 = ["ינאי"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 39).take 2 = ["רבי", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yannai» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 13).take 5 = ["כל", "שאין", "לו", "ארבעה", "חווקין:"]) ∧
    (noPrivilege 3 = true ∧ noPrivilege 4 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (l : Bool) :
    (inPassage «rabbi-yannai» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 35).take 7 = ["משום", "דקא", "בעי", "איפלוגי", "רבי", "יהודה", "בסיפא"]) ∧
    (explainsWindow true false = true ∧ explainsWindow false l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.EgyptianLadderAndWindow
