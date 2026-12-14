import VerifiedTalmud.Catalog
/-! 78a:20. The flags record that most of the body is covered and that the person minds it. Rabbinic extensions of the rule are not modeled. -/
namespace Talmud.MajorityAndMindingBarrier
open Catalog

def words : List String := ["וכי", "תימא", "משום", "דרבי", "יצחק", "דאמר", "רבי", "יצחק", "דבר", "תורה", "רובו", "ומקפיד", "עליו", "חוצץ", "רובו", "שאינו", "מקפיד", "עליו", "אינו", "חוצץ"]

abbrev blocks (most minds : Bool) := most && minds

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((words.drop 4).take 1 = ["יצחק"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 10).take 4 = ["רובו", "ומקפיד", "עליו", "חוצץ"]) ∧
    (blocks true m = true ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 14).take 6 = ["רובו", "שאינו", "מקפיד", "עליו", "אינו", "חוצץ"]) ∧
    (blocks a false = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.MajorityAndMindingBarrier
