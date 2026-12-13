import VerifiedTalmud.Catalog
/-! 3b:21. Follow the attributions in the reversed version only. An initial collection and a treasury allocation give different feasibility results exactly when only one source is available. Restricting the model to the two positions recorded here, funding with an allocation alone identifies Shimon. The reverse situation identifies Yehuda. -/
namespace Talmud.YehudaAndShimonOnTheSourceOfPayment
open Catalog

def words : List String := ["ואיבעית", "אימא", "רב", "כאידך", "תנא", "סבר", "דתניא", "איפכא", "בתחילה", "גובין", "להן", "דברי", "רבי", "יהודה", "ר\"ש", "אומר", "מתרומת", "הלשכה", "הן", "באין"]

def sources (p : Person) (collect treasury : Bool) := if p = «rabbi-yehudah-b-ilai» then collect else if p = «shimon-bar-yochai» then treasury else false

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 2).take 3 = ["רב", "כאידך", "תנא"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 12).take 2 = ["רבי", "יהודה"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 14).take 1 = ["ר\"ש"]) else
  false

theorem textualCase (c t : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 8).take 3 = ["בתחילה", "גובין", "להן"] ∧
     (words.drop 16).take 4 = ["מתרומת", "הלשכה", "הן", "באין"]) ∧
    (sources «rabbi-yehudah-b-ilai» c t ≠ sources «shimon-bar-yochai» c t ↔ c ≠ t) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases t <;> decide

theorem consequence (p : Person) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 6).take 2 = ["דתניא", "איפכא"] ∧
     (words.drop 11).take 3 = ["דברי", "רבי", "יהודה"] ∧
     (words.drop 14).take 4 = ["ר\"ש", "אומר", "מתרומת", "הלשכה"]) ∧
    (p = «rabbi-yehudah-b-ilai» ∨ p = «shimon-bar-yochai» → ((sources p false true = true ↔ p = «shimon-bar-yochai») ∧ (sources p true false = true ↔ p = «rabbi-yehudah-b-ilai»))) := by
  refine ⟨by decide, ?_⟩
  rintro (rfl|rfl) <;> decide

end Talmud.YehudaAndShimonOnTheSourceOfPayment
