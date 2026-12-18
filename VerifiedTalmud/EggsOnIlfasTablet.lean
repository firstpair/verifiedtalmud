import VerifiedTalmud.Catalog
/-! 70a:11–13. The flag says whether the item is detached. People do not eat it that way, so the intention is void. -/
namespace Talmud.EggsOnIlfasTablet
open Catalog

def paragraph11 : List String := ["אמר", "ליה", "כי", "תניא", "ההיא", "לענין", "איחיובי", "מיתה", "וחומש", "דאי", "תליש", "ואכיל", "תלוש", "הוא", "ואי", "גחין", "ואכיל", "בטלה", "דעתו", "אצל", "כל", "אדם"]
def paragraph12 : List String := ["ומאי", "שנא", "מדכתב", "אפינקסא", "דאילפא", "ביצי", "נבלת", "העוף", "הטהור", "מקצתן", "בחוץ", "ומקצתן", "בפנים", "מבפנים", "מטמאין", "בגדים", "אבית", "הבליעה", "מבחוץ", "אין", "מטמאין", "בגדים", "אבית", "הבליעה"]
def paragraph13 : List String := ["תלוש", "עבידי", "אינשי", "דאכלי", "הכי", "במחובר", "לא", "עבידי", "אינשי", "דאכלי"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev eaten2278 (detached : Bool) := detached

def inPassage (p : Person) : Bool :=
  if p = «ilfa» then decide ((words.drop 26).take 1 = ["דאילפא"]) else
  false

theorem textualCase  :
    (inPassage «ilfa» = true ∧
     (words.drop 46).take 5 = ["תלוש", "עבידי", "אינשי", "דאכלי", "הכי"]) ∧
    (eaten2278 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «ilfa» = true ∧
     (words.drop 51).take 5 = ["במחובר", "לא", "עבידי", "אינשי", "דאכלי"]) ∧
    (eaten2278 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EggsOnIlfasTablet
