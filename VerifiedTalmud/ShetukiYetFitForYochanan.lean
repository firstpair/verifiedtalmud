import VerifiedTalmud.Catalog
/-! 13b:14. The first flag records that the child is a shetuki, the second follows Rabbi Yoḥanan’s ruling; on his view the child is called shetuki and is still fit. Rabbi Elazar, the objector, is written ר״א and is not linked. It read shetuki as unfit until the father’s lineage is proven. -/
namespace Talmud.ShetukiYetFitForYochanan
open Catalog

def words : List String := ["איתיביה", "ר\"א", "לרבי", "יוחנן", "בד\"א", "בעדות", "אשה", "בגופה", "אבל", "עדות", "אשה", "בבתה", "דברי", "הכל", "הולד", "שתוקי", "מאי", "לאו", "שתוקי", "ופסול", "לא", "שתוקי", "וכשר"]

abbrev childFit (shetuki yochananView : Bool) := !shetuki || yochananView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 2).take 2 = ["לרבי", "יוחנן"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 20).take 3 = ["לא", "שתוקי", "וכשר"]) ∧
    (childFit true y = y) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 12).take 4 = ["דברי", "הכל", "הולד", "שתוקי"]) ∧
    (childFit true false = false ∧ childFit false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ShetukiYetFitForYochanan
