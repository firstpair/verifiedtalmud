import VerifiedTalmud.Catalog
/-! 7a:15. Use the aligned explanation. Count accompanying scholars in addition to the husband before the extra rabbinic clause. The first tanna adds two scholars. Rabbi Yehuda retains the baseline. -/
namespace Talmud.EscortInTheAdditionalClause
open Catalog

def words : List String := ["רבי", "יהודה", "היינו", "תנא", "קמא", "איכא", "בינייהו", "אבל", "אמרו"]

abbrev escorts (yehuda additional : Bool) : Nat := if additional && !yehuda then 2 else 0

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 0).take 2 = ["רבי", "יהודה"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 5 = ["רבי", "יהודה", "היינו", "תנא", "קמא"]) ∧
    (escorts y false = 0) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 5).take 4 = ["איכא", "בינייהו", "אבל", "אמרו"]) ∧
    (escorts false a ≠ escorts true a ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.EscortInTheAdditionalClause
