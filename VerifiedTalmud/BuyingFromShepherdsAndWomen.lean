import VerifiedTalmud.Catalog
/-! 118b:14–15. Sellers: 0 a shepherd, 1 a watchman of produce, 2 an owner. Item 9 stands for eggs and chickens; other numbers are the wool, milk, kids, wood and fruit named in the mishna. One may not buy them from shepherds or watchmen, but eggs and chickens may be bought anywhere. Regions and goods: 0 Judea with woolens, 1 Galilee with linen, 2 Sharon with calves. Goods may be bought from women where they customarily make them, but never when the seller says to hide them. -/
namespace Talmud.BuyingFromShepherdsAndWomen
open Catalog

def paragraph14 : List String := ["מתני׳", "אין", "לוקחין", "מן", "הרועים", "צמר", "וחלב", "וגדיים", "ולא", "משומרי", "פירות", "עצים", "ופירות"]
def paragraph15 : List String := ["אבל", "לוקחין", "מן", "הנשים", "כלי", "צמר", "ביהודה", "וכלי", "פשתן", "בגליל", "ועגלים", "בשרון", "וכולן", "שאמרו", "להטמין", "אסור", "ולוקחין", "ביצים", "ותרנגולין", "מכל", "מקום:"]

def words : List String := paragraph14 ++ paragraph15
abbrev mayBuy (seller item : Nat) : Bool := item == 9 || !(seller ≤ 1)
abbrev allowedFromWomen (region item : Nat) (hide : Bool) : Bool := region == item && !hide

theorem textualCase  :
    ((words.drop 1).take 7 = ["אין", "לוקחין", "מן", "הרועים", "צמר", "וחלב", "וגדיים"]) ∧
    (mayBuy 0 0 = false ∧ mayBuy 1 3 = false ∧ mayBuy 0 9 = true ∧ mayBuy 2 0 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 25).take 4 = ["וכולן", "שאמרו", "להטמין", "אסור"]) ∧
    ((∀ r i : Nat, allowedFromWomen r i true = false) ∧ allowedFromWomen 0 0 false = true ∧ allowedFromWomen 0 1 false = false) := by
  refine ⟨by decide, ?_⟩
  simp [allowedFromWomen]

end Talmud.BuyingFromShepherdsAndWomen
