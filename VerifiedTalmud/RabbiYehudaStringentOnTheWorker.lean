import VerifiedTalmud.Catalog
/-! 46a:7. The flag says the employer partly admits the claim. Rabbi Yehuda requires a partial admission. In the mishna he is stringent, restricting when the worker swears, so he cannot be the source of a leniency. -/
namespace Talmud.RabbiYehudaStringentOnTheWorker
open Catalog

def words : List String := ["הי", "ר'", "יהודה", "אילימא", "ר'", "יהודה", "דמתניתין", "אחמורי", "קא", "מחמיר", "דתנן", "רבי", "יהודה", "אומר", "עד", "שתהא", "שם", "מקצת", "הודאה"]

abbrev workerSwearsAndTakes (sage : Person) (partialAdmission : Bool) : Bool := !(decide (sage = «rabbi-yehudah-b-ilai»)) || partialAdmission

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 11).take 3 = ["רבי", "יהודה", "אומר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 11).take 8 = ["רבי", "יהודה", "אומר", "עד", "שתהא", "שם", "מקצת", "הודאה"]) ∧
    (workerSwearsAndTakes «rabbi-yehudah-b-ilai» true = true ∧ workerSwearsAndTakes «rabbi-yehudah-b-ilai» false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 7).take 3 = ["אחמורי", "קא", "מחמיר"]) ∧
    (workerSwearsAndTakes «rabbi-yehudah-b-ilai» false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RabbiYehudaStringentOnTheWorker
