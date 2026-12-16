import VerifiedTalmud.Catalog
/-! 79b:11. The answer accepts that possibility for the convert under the stated assumptions. The answer explains the wording as parallel to Rabbi Yehoshua’s. Both readings allow ḥalitza, so mentioning it alone does not exclude marriage. -/
namespace Talmud.ParallelPhrasingAndTheConvert
open Catalog

def words : List String := ["אי", "הכי", "יבומי", "נמי", "מייבם", "אין", "הכי", "נמי", "ואיידי", "דאמר", "ר'", "יהושע", "חולץ", "אמר", "איהו", "נמי", "חולץ"]

abbrev available112 (exclusive marriage : Bool) := !marriage || !exclusive

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 10).take 2 = ["ר'", "יהושע"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 0).take 8 = ["אי", "הכי", "יבומי", "נמי", "מייבם", "אין", "הכי", "נמי"]) ∧
    (available112 false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (e : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 8).take 9 = ["ואיידי", "דאמר", "ר'", "יהושע", "חולץ", "אמר", "איהו", "נמי", "חולץ"]) ∧
    (available112 e false = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.ParallelPhrasingAndTheConvert
