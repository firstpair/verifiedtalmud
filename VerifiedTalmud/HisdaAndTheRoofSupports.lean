import VerifiedTalmud.Catalog
/-! 33b:9–10. The amended explanation distinguishes the presence of posts from their serving as doorposts. Purely structural posts are the sole disagreement with a presence-only test. Assume the observed absence reflects exemption and that the other requirements hold. With posts present, the proposed explanation forces the support-only category. -/
namespace Talmud.HisdaAndTheRoofSupports
open Catalog

def paragraph9 : List String := ["אמר", "רבה", "בר", "שילא", "אמר", "רב", "חסדא", "אכסדרה", "פטורה", "מן", "המזוזה", "לפי", "שאין", "לה", "פצימין", "הא", "יש", "לה", "פצימין", "חייב", "לחיזוק", "תקרה", "הוא", "דעבידי"]
def paragraph10 : List String := ["הכי", "קאמר", "אע\"פ", "שיש", "לה", "פצימין", "פטורה", "שאין", "עשויין", "אלא", "לחיזוק", "לתקרה", "אמר", "אביי", "חזינא", "להו", "לאיספלידי", "דבי", "מר", "דאית", "להו", "פצימי", "ולית", "להו", "מזוזתא", "קסבר", "לחיזוק", "תקרה", "הוא", "דעבידי"]

def words : List String := paragraph9 ++ paragraph10
def testDoor (posts supportOnly : Bool) := posts && !supportOnly

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 5).take 2 = ["רב", "חסדא"]) else
  if p = «abaye» then decide ((words.drop 37).take 1 = ["אביי"]) else
  false

theorem textualCase (p s : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 11).take 4 = ["לפי", "שאין", "לה", "פצימין"] ∧
     (words.drop 26).take 5 = ["אע\"פ", "שיש", "לה", "פצימין", "פטורה"] ∧
     (words.drop 34).take 2 = ["לחיזוק", "לתקרה"]) ∧
    (testDoor p s ≠ p ↔ p = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases s <;> decide

theorem consequence (p s : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 43).take 6 = ["דאית", "להו", "פצימי", "ולית", "להו", "מזוזתא"] ∧
     (words.drop 20).take 4 = ["לחיזוק", "תקרה", "הוא", "דעבידי"]) ∧
    (p = true → (testDoor p s = false ↔ s = true)) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases s <;> decide

end Talmud.HisdaAndTheRoofSupports
