import VerifiedTalmud.Catalog
/-! 155b:5. The first flag records whether the animal can bring the food back. The second records use of a utensil, which Rav Yehuda does not mention. Compare both definitions of the first term on the same case. -/
namespace Talmud.ForceFeedingDefinitions
open Catalog

def words : List String := ["אין", "מאמירין:", "איזו", "היא", "המראה", "ואיזו", "היא", "הלעטה", "אמר", "רב", "יהודה", "המראה", "למקום", "שאינה", "יכולה", "להחזיר", "הלעטה", "למקום", "שיכולה", "להחזיר", "רב", "חסדא", "אמר", "אידי", "ואידי", "למקום", "שאינה", "יכולה", "להחזיר", "והמראה", "בכלי", "הלעטה", "ביד"]

abbrev yehudaStuffing (canReturn _utensil : Bool) := !canReturn
abbrev chisdaStuffing (canReturn utensil : Bool) := !canReturn && utensil

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 10).take 1 = ["יהודה"]) else
  if p = «rav-chisda» then decide ((words.drop 21).take 1 = ["חסדא"]) else
  false

theorem textualCase (c u : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 11).take 9 = ["המראה", "למקום", "שאינה", "יכולה", "להחזיר", "הלעטה", "למקום", "שיכולה", "להחזיר"]) ∧
    (yehudaStuffing c u = true ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases u <;> decide

theorem consequence (c u : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 23).take 10 = ["אידי", "ואידי", "למקום", "שאינה", "יכולה", "להחזיר", "והמראה", "בכלי", "הלעטה", "ביד"]) ∧
    (yehudaStuffing c u ≠ chisdaStuffing c u ↔ c = false ∧ u = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases u <;> decide

end Talmud.ForceFeedingDefinitions
