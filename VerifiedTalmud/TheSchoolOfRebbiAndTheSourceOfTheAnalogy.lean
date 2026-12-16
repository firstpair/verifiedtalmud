import VerifiedTalmud.Catalog
/-! 73a:4. The initial question supposes reliance solely on an a fortiori inference. The school of Rebbi identifies a textual comparison. Both arguments may be present. The closing question turns to what the comparison teaches. -/
namespace Talmud.TheSchoolOfRebbiAndTheSourceOfTheAnalogy
open Catalog

def words : List String := ["וכי", "עונשין", "מן", "הדין", "דבי", "רבי", "תנא", "הקישא", "הוא", "(דברים", "כב,", "כו)", "כי", "כאשר", "יקום", "איש", "על", "רעהו", "ורצחו", "נפש", "וכי", "מה", "למדנו", "מרוצח"]

abbrev restsOnly114 (inference textual : Bool) := inference && !textual

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 4).take 2 = ["דבי", "רבי"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 0).take 4 = ["וכי", "עונשין", "מן", "הדין"] ∧
     (words.drop 4).take 5 = ["דבי", "רבי", "תנא", "הקישא", "הוא"]) ∧
    (restsOnly114 i true = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (t : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 7).take 2 = ["הקישא", "הוא"] ∧
     (words.drop 12).take 6 = ["כי", "כאשר", "יקום", "איש", "על", "רעהו"] ∧
     (words.drop 20).take 4 = ["וכי", "מה", "למדנו", "מרוצח"]) ∧
    (restsOnly114 true t = false ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.TheSchoolOfRebbiAndTheSourceOfTheAnalogy
