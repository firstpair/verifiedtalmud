import VerifiedTalmud.Catalog
/-! 53b:2. Compare the closing word of Samuel’s promise with the word introducing Rabbi Yohanan’s gloss. Fix the common time. The inference concerning Saul’s forgiveness relies on interpreting togetherness as equal standing with Samuel. -/
namespace Talmud.WithMeInTheSamePartition
open Catalog

def words : List String := ["ואמר", "ר'", "יוחנן", "מניין", "שמחל", "לו", "הקב\"ה", "על", "אותו", "עון", "שנאמר", "(שמואל", "א", "כח,", "יט)", "מחר", "אתה", "ובניך", "עמי", "עמי", "במחיצתי"]

abbrev supportsForgiveness (sharedTime sharedStanding : Bool) := sharedTime && sharedStanding

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 2 = ["ר'", "יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 15).take 6 = ["מחר", "אתה", "ובניך", "עמי", "עמי", "במחיצתי"]) ∧
    (words.reverse.take 3 = ["במחיצתי","עמי","עמי"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 3).take 7 = ["מניין", "שמחל", "לו", "הקב\"ה", "על", "אותו", "עון"] ∧
     (words.drop 19).take 2 = ["עמי", "במחיצתי"]) ∧
    (supportsForgiveness true s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.WithMeInTheSamePartition
