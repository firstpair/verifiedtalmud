import VerifiedTalmud.Catalog
/-! 66b:6–8. The flag says whether the change was in the pinching. Then the clause on misuse would oppose Rabbi Yehoshua. In squeezing out the blood, consistent with him. -/
namespace Talmud.BirdBurntOfferingChangedRite
open Catalog

def paragraph6 : List String := ["עולת", "העוף", "כו'", "דשני", "במאי"]
def paragraph7 : List String := ["אילימא", "דשני", "במליקה", "מדקתני", "סיפא", "כולן", "אין", "מטמאין", "בבית", "הבליעה", "ומועלין", "בהן", "נימא", "דלא", "כרבי", "יהושע", "דאי", "כר'", "יהושע", "האמר", "אין", "מועלין"]
def paragraph8 : List String := ["ואלא", "במיצוי"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev agreesYehoshua2438 (pinching : Bool) : Bool := !pinching

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 18).take 3 = ["דלא", "כרבי", "יהושע"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 5).take 3 = ["אילימא", "דשני", "במליקה"]) ∧
    (agreesYehoshua2438 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 27).take 2 = ["ואלא", "במיצוי"]) ∧
    (agreesYehoshua2438 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BirdBurntOfferingChangedRite
