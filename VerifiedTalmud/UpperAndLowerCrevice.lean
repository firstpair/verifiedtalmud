import VerifiedTalmud.Catalog
/-! 28b:1–3. Remedies are numbered: 1 is the bramble kernel after the burnt bundle of seven seeds, 2 the fat of a goat that has not given birth, 3 the alternatives such as dried pumpkin leaves. The first flag says the crevice is the upper one, the second that goat fat is at hand. For the upper crevice the bramble remedy applies whatever else is at hand. The bramble remedy is limited to the upper crevice. For the lower one goat fat is used, and only when it is lacking does one turn to the further remedies of three pumpkin leaves, snail shells or waxed oil. -/
namespace Talmud.UpperAndLowerCrevice
open Catalog

def paragraph1 : List String := ["בפיקעא", "אורי", "ליה", "רבי", "אמי", "ואמרי", "לה", "רבי", "אסי", "אורי", "ליה", "ליתי", "שב", "ביני", "אהלא", "תולנא", "וצייר", "ליה", "בחללא", "דבי", "צוארא", "וליכריך", "עילויה", "נירא", "ברקא", "וטמיש", "ליה", "בנטפא", "חיורא", "וליקליה", "ובדר", "ליה", "עילויה", "אדהכי", "והכי", "ליתי", "קשיתא", "דאסנא", "לינח", "פיקעא", "להדי", "פיקעא"]
def paragraph2 : List String := ["וה\"מ", "פיקעא", "עילאה", "פיקעא", "תתאה", "מאי", "לייתי", "תרבא", "דצפירתא", "דלא", "אפתח", "וליפשר", "ולישדי", "ביה"]
def paragraph3 : List String := ["ואי", "לא", "לייתי", "תלת", "טרפא", "קרא", "דמייבשי", "בטולא", "וליקלי", "וליבדר", "עילויה", "ואי", "לא", "לייתי", "משקדי", "חלזוני", "ואי", "לא", "מייתי", "משח", "קירא", "ולינקוט", "בשחקי", "דכיתנא", "בקייטא", "ודעמר", "גופנא", "בסיתווא"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev remedy (upper goatFat : Bool) : Nat := if upper then 1 else if goatFat then 2 else 3

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((words.drop 1).take 4 = ["אורי", "ליה", "רבי", "אמי"]) else
  if p = «rabbi-assi» then decide ((words.drop 5).take 4 = ["ואמרי", "לה", "רבי", "אסי"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-assi» = true ∧
     (words.drop 38).take 4 = ["לינח", "פיקעא", "להדי", "פיקעא"]) ∧
    (remedy true g = 1) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (g : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-assi» = true ∧
     (words.drop 45).take 6 = ["פיקעא", "תתאה", "מאי", "לייתי", "תרבא", "דצפירתא"]) ∧
    (remedy false g ≠ 1 ∧ (remedy false g = 2 ↔ g = true)) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.UpperAndLowerCrevice
