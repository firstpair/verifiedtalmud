import VerifiedTalmud.Catalog
import VerifiedTalmud.SederOlamAndTheThirdInheritance
/-! 82b:1. The aligned translation and the question on 82a:13 identify the first person as Rabbi Yoḥanan. In 82b:3 he identifies Rabbi Yosei as the teacher of Seder Olam. Use the following discussion’s distinction between the Rabbis and Rabbi Yosei about continuing biblical force. Compare only the two periods in the imported model. -/
namespace Talmud.YohananAnswersInAccordWithYosei
open Catalog

def words : List String := ["ואנא", "דאמרי", "כרבי", "יוסי"]

abbrev status1422 := Talmud.SederOlamAndTheThirdInheritance.tithesBiblical
abbrev attribution1422 := Talmud.SederOlamAndTheThirdInheritance.paragraph3

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 0).take 1 = ["ואנא"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 2).take 2 = ["כרבי", "יוסי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 0).take 4 = ["ואנא", "דאמרי", "כרבי", "יוסי"]) ∧
    (attribution1422.getLast? = some "יוסי" ∧ status1422 true true = true ∧ status1422 false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 2).take 2 = ["כרבי", "יוסי"]) ∧
    (status1422 true t ≠ status1422 false t ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.YohananAnswersInAccordWithYosei
