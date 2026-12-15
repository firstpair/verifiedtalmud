import VerifiedTalmud.Catalog
/-! 99a:22. One who studies Torah and does not review it is like one who sows and does not reap. The first flag is study; the second review. One who studies Torah and forgets it is like a woman who gives birth and buries the child. Rabbi Yehoshua is taken to be Rabbi Yehoshua ben Ḥananya. The first flag is study; the second forgetting. -/
namespace Talmud.StudyWithoutReviewAndForgetting
open Catalog

def words : List String := ["רבי", "יהושע", "בן", "קרחה", "אומר", "כל", "הלומד", "תורה", "ואינו", "חוזר", "עליה", "דומה", "לאדם", "שזורע", "ואינו", "קוצר", "רבי", "יהושע", "אומר", "כל", "הלומד", "תורה", "ומשכחה", "דומה", "לאשה", "שיולדת", "וקוברת"]

abbrev fruitful (studies reviews : Bool) : Bool := studies && reviews
abbrev keeps (studies forgets : Bool) : Bool := studies && !forgets

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-korha» then decide ((words.drop 0).take 4 = ["רבי", "יהושע", "בן", "קרחה"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 0).take 2 = ["רבי", "יהושע"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yehoshua-b-korha» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 12).take 4 = ["לאדם", "שזורע", "ואינו", "קוצר"]) ∧
    (fruitful s false = false ∧ fruitful true true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-yehoshua-b-korha» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 24).take 3 = ["לאשה", "שיולדת", "וקוברת"]) ∧
    (keeps s true = false ∧ keeps true false = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.StudyWithoutReviewAndForgetting
