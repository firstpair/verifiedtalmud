import VerifiedTalmud.Catalog
/-! 21b:8. The flags mark that the moon was seen clearly by all and Rabbi Yosei’s view. The anonymous mishna lets them travel on Shabbat whether or not it was seen clearly. Rabbi Yosei: if it was seen clearly, the court will see it too, so the witnesses do not desecrate Shabbat; if not, they do. -/
namespace Talmud.NewMoonSeenClearly
open Catalog

def words : List String := ["מתני׳", "בין", "שנראה", "בעליל", "בין", "שלא", "נראה", "בעליל", "מחללין", "עליו", "את", "השבת", "רבי", "יוסי", "אומר", "אם", "נראה", "בעליל", "אין", "מחללין", "עליו", "את", "השבת"]

abbrev desecrate (seenClearly yoseView : Bool) : Bool := !(seenClearly && yoseView)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 12).take 2 = ["רבי", "יוסי"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 1).take 11 = ["בין", "שנראה", "בעליל", "בין", "שלא", "נראה", "בעליל", "מחללין", "עליו", "את", "השבת"]) ∧
    (desecrate s false = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (y : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 12).take 8 = ["רבי", "יוסי", "אומר", "אם", "נראה", "בעליל", "אין", "מחללין"]) ∧
    (desecrate true true = false ∧ desecrate false y = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.NewMoonSeenClearly
