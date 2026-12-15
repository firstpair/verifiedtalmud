import VerifiedTalmud.Catalog
/-! 79b:1. With the community half pure and half impure (numbers: impure, pure), the impure are not a majority, which would let them keep the first in impurity. They are not a minority either, which is what sends people to the second Pesaḥ. -/
namespace Talmud.HalfImpureKeepNeitherPesach
open Catalog

def words : List String := ["וטמאין", "אין", "עושין", "לא", "את", "הראשון", "ולא", "את", "השני", "בראשון", "לא", "עבדי", "דלא", "הוו", "רובא", "בשני", "לא", "עבדי", "דלא", "הוו", "מיעוטא"]

abbrev performsFirst (impure pure : Nat) : Bool := decide (impure > pure)
abbrev performsSecond (impure pure : Nat) : Bool := decide (impure < pure)

theorem textualCase  :
    ((words.drop 9).take 6 = ["בראשון", "לא", "עבדי", "דלא", "הוו", "רובא"]) ∧
    (performsFirst 50 50 = false ∧ performsFirst 60 40 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 15).take 6 = ["בשני", "לא", "עבדי", "דלא", "הוו", "מיעוטא"]) ∧
    (performsSecond 50 50 = false ∧ performsSecond 40 60 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HalfImpureKeepNeitherPesach
