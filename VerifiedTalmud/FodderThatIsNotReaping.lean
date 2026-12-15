import VerifiedTalmud.Catalog
/-! 71b:8. First flag: the crop had reached a third of its growth; second: the view of Rabbi Meir. Even then he said it is not called reaping. The same flags. If there it is not reaping, here all the more so; the mishna would not need to permit it. -/
namespace Talmud.FodderThatIsNotReaping
open Catalog

def words : List String := ["אלא", "אי", "אמרת", "מתניתין", "נמי", "בשהביא", "שליש", "השתא", "ומה", "התם", "דקצירה", "(דהתם)", "אמר", "רבי", "מאיר", "לא", "שמה", "קצירה", "הכא", "לא", "כל", "שכן"]

abbrev isReaping (thirdGrown meirView : Bool) : Bool := thirdGrown && !meirView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 14).take 1 = ["מאיר"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 12).take 6 = ["אמר", "רבי", "מאיר", "לא", "שמה", "קצירה"]) ∧
    (isReaping true true = false ∧ isReaping false m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 18).take 4 = ["הכא", "לא", "כל", "שכן"]) ∧
    (isReaping true false = true ∧ isReaping t true = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.FodderThatIsNotReaping
