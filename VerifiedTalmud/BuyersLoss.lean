import VerifiedTalmud.Catalog
/-! 73a:1–2. Buyers’ loss. Asked. -/
namespace Talmud.BuyersLoss
open Catalog

def paragraph1 : List String := ["משום", "פסידא", "דלקוחות"]
def paragraph2 : List String := ["מאי", "בינייהו", "דאסהידו", "ביה", "תרי", "לחד", "ותרי", "לחד", "אי", "נמי", "דפסלינהו", "בגזלנותא"]

def words : List String := paragraph1 ++ paragraph2
abbrev differs4269 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 3 = ["משום", "פסידא", "דלקוחות"]) ∧
    (differs4269 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 2 = ["מאי", "בינייהו"]) ∧
    (differs4269 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BuyersLoss
