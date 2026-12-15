import VerifiedTalmud.Catalog
/-! 84a:19–21. Condition 0 is to eat pig meat, 1 intercourse with my father or your father, 2 intercourse with so-and-so. For Abaye a forbidden condition is like an impossible one and void, so the father condition is void and needs no mention. The conditions are as above. For Rava the general principle adds “my father and your father”, whom she cannot make sin, and “like this” excludes pig meat, which she can eat and be flogged. -/
namespace Talmud.PigMeatOrMyFather
open Catalog

def paragraph19 : List String := ["ואילו", "על", "מנת", "שתבעלי", "לאבא", "ולאביך", "לא", "קתני", "לאביי", "ניחא", "לרבא", "קשיא"]
def paragraph20 : List String := ["אמר", "לך", "רבא", "בשלמא", "בשר", "חזיר", "אפשר", "דאכלה", "ולקיא", "פלוני", "נמי", "אפשר", "דמשחדא", "ביה", "בממונא", "אלא", "אבא", "ואביך", "בדידה", "קיימא", "נהי", "דאיהי", "עבדא", "איסורא", "אבא", "ואביך", "מי", "עבדי", "איסורא"]
def paragraph21 : List String := ["לרבא", "כלל", "לאתויי", "אבא", "ואביך", "כזה", "למעוטי", "בשר", "חזיר"]

def words : List String := paragraph19 ++ paragraph20 ++ paragraph21
abbrev conditionVoid (followsRava : Bool) (condition : Nat) : Bool := if followsRava then decide (condition = 1) else decide (condition < 2)

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 8).take 2 = ["לאביי", "ניחא"]) else
  if p = «rava» then decide ((words.drop 10).take 2 = ["לרבא", "קשיא"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 8).take 4 = ["לאביי", "ניחא", "לרבא", "קשיא"]) ∧
    (conditionVoid false 0 = true ∧ conditionVoid false 1 = true ∧ conditionVoid false 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 41).take 9 = ["לרבא", "כלל", "לאתויי", "אבא", "ואביך", "כזה", "למעוטי", "בשר", "חזיר"]) ∧
    (conditionVoid true 1 = true ∧ conditionVoid true 0 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PigMeatOrMyFather
