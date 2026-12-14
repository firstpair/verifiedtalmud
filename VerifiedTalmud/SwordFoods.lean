import VerifiedTalmud.Catalog
/-! 62a:1. Count coarse salt, hard barley bread and onions. It names dry bread, salt and onions. -/
namespace Talmud.SwordFoods
open Catalog

def words : List String := ["חרב", "תאכלו", "אמר", "רבא", "מילחא", "גללניתא", "נהמא", "דשערי", "אקושא", "ובצלי", "דאמר", "מר", "פת", "פורני", "חריבה", "במלח", "ובצלים", "קשים", "לגוף", "כחרבות"]

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 3).take 1 = ["רבא"]) else
  false

theorem textualCase (a b c : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 4).take 6 = ["מילחא", "גללניתא", "נהמא", "דשערי", "אקושא", "ובצלי"]) ∧
    (a = 1 → b = 1 → c = 1 → a + b + c = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (x y : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 12).take 8 = ["פת", "פורני", "חריבה", "במלח", "ובצלים", "קשים", "לגוף", "כחרבות"]) ∧
    (x = 3 → y = 3 → x = y) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.SwordFoods
