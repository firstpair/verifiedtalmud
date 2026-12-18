import VerifiedTalmud.Catalog
/-! 11a:1–3. The flags say whether the item is offerable and fixed with the meal offering from the start; a stone is neither. Yes; frankincense is both, so the mishna must state it. -/
namespace Talmud.StoneSaltFrankincense
open Catalog

def paragraph1 : List String := ["או", "קורט", "לבונה", "פסול:", "כל", "הני", "למה", "לי"]
def paragraph2 : List String := ["צריכא", "דאי", "תנא", "צרור", "משום", "דלאו", "בת", "הקרבה", "היא", "אבל", "מלח", "דבת", "הקרבה", "היא", "אימא", "תתכשר"]
def paragraph3 : List String := ["ואי", "תנא", "מלח", "דלא", "איקבע", "בהדי", "מנחה", "מעיקרא", "(שאינו", "מולח", "אלא", "הקומץ", "בלבד)", "אבל", "לבונה", "דאיקבע", "בהדי", "מנחה", "מעיקרא", "אימא", "תתכשר", "קמ\"ל:"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev needsTeaching2323 (offerable fixedWithMeal : Bool) := offerable && fixedWithMeal

theorem textualCase  :
    ((words.drop 12).take 5 = ["משום", "דלאו", "בת", "הקרבה", "היא"]) ∧
    (needsTeaching2323 false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 37).take 9 = ["אבל", "לבונה", "דאיקבע", "בהדי", "מנחה", "מעיקרא", "אימא", "תתכשר", "קמ\"ל:"]) ∧
    (needsTeaching2323 true true = true ∧ needsTeaching2323 true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.StoneSaltFrankincense
