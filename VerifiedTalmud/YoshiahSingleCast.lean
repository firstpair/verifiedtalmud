import VerifiedTalmud.Catalog
/-! 39a:12. Assign each seed its sowing event. If the grape seed came earlier, no choice of barley event can produce one cast with the wheat. Hold the wheat and grape events fixed. Change only barley. -/
namespace Talmud.YoshiahSingleCast
open Catalog

def words : List String := ["ותו", "חזיוהו", "לההוא", "גברא", "דקא", "זרע", "חטי", "ושערי", "בי", "גופני", "א\"ל", "ניתי", "מר", "נשמתיה", "א\"ל", "לא", "צהריתו", "לא", "קיימא", "לן", "כרבי", "יאשיה", "דאמר", "עד", "שיזרע", "חטה", "ושעורה", "וחרצן", "במפולת", "יד"]

abbrev sameCast (w b g : Nat) := w = b ∧ b = g

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yoshiah» then decide ((words.drop 21).take 1 = ["יאשיה"]) else
  false

theorem textualCase (g w b : Nat) :
    (inPassage «rabbi-yoshiah» = true ∧
     (words.drop 5).take 5 = ["זרע", "חטי", "ושערי", "בי", "גופני"] ∧
     (words.drop 23).take 7 = ["עד", "שיזרע", "חטה", "ושעורה", "וחרצן", "במפולת", "יד"]) ∧
    (g < w → ¬ sameCast w b g) := by
  refine ⟨by decide, ?_⟩
  unfold sameCast
  omega

theorem consequence (w b g : Nat) :
    (inPassage «rabbi-yoshiah» = true ∧
     (words.drop 20).take 2 = ["כרבי", "יאשיה"] ∧
     (words.drop 25).take 5 = ["חטה", "ושעורה", "וחרצן", "במפולת", "יד"]) ∧
    ((¬ sameCast w b g ∧ sameCast w g g) ↔ w = g ∧ b ≠ g) := by
  refine ⟨by decide, ?_⟩
  unfold sameCast
  omega

end Talmud.YoshiahSingleCast
