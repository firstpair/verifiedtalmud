import VerifiedTalmud.Catalog
/-! 28b:16. The question introduces examples on 29a. Model a whole portion and half a portion with price left unspoken. For a fixed half portion, the verbal request is independent of price. The expressions differ across towns. -/
namespace Talmud.ARequestWithoutNamingThePrice
open Catalog

def words : List String := ["גמ׳", "היכי", "עביד", "כי", "הא"]

abbrev request552 (half : Bool) (_price : Nat) := if half then "half portion" else "portion"

theorem textualCase (p : Nat) :
    ((words.drop 1).take 2 = ["היכי", "עביד"]) ∧
    (request552 true p ≠ request552 false p) := by
  refine ⟨by decide, ?_⟩
  simp [request552]

theorem consequence (p q : Nat) :
    ((words.drop 3).take 2 = ["כי", "הא"]) ∧
    (request552 true p = request552 true q) := by
  refine ⟨by decide, ?_⟩
  rfl

end Talmud.ARequestWithoutNamingThePrice
