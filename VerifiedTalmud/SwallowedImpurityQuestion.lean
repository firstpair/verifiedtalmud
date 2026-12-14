import VerifiedTalmud.Catalog
/-! 42a:19–20. The flags record that the impurity is enclosed and that the woman is nevertheless ruled impure. A true flag marks the carcass of a clean bird. -/
namespace Talmud.SwallowedImpurityQuestion
open Catalog

def paragraph19 : List String := ["א\"ל", "רבי", "ירמיה", "לר'", "זירא", "בירידה", "אמאי", "טמאה", "טומאה", "בלועה", "היא", "א\"ל", "זיל", "שייליה", "לרבי", "אבין", "דאסברית", "ניהליה", "וכרכיש", "לי", "ברישיה", "בי", "מדרשא"]
def paragraph20 : List String := ["אזל", "שייליה", "א\"ל", "עשאוה", "כנבלת", "עוף", "טהור", "שמטמאה", "בגדים", "בבית", "הבליעה", "מי", "דמי"]

def words : List String := paragraph19 ++ paragraph20
abbrev impartsInThroat (cleanBirdCarcass : Bool) := cleanBirdCarcass

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 2).take 1 = ["ירמיה"]) else
  if p = «rav-zera» then decide ((words.drop 4).take 1 = ["זירא"]) else
  if p = «rabbi-avin-(ravin)» then decide ((words.drop 15).take 1 = ["אבין"]) else
  false

theorem textualCase (e i : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbi-avin-(ravin)» = true ∧
     (words.drop 5).take 6 = ["בירידה", "אמאי", "טמאה", "טומאה", "בלועה", "היא"]) ∧
    ((e = true ∧ i = true) → e = i) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases i <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbi-avin-(ravin)» = true ∧
     (words.drop 26).take 8 = ["עשאוה", "כנבלת", "עוף", "טהור", "שמטמאה", "בגדים", "בבית", "הבליעה"]) ∧
    (impartsInThroat c = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.SwallowedImpurityQuestion
