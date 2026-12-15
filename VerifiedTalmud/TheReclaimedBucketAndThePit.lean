import VerifiedTalmud.Catalog
/-! 30a:13. Ravina’s numbered identity remains unspecified. Assume the bucket owner and pit owner are distinct and damage follows removal. Model the reported ground of liability alone. The aligned explanation supplies damage by the exposed pit. -/
namespace Talmud.TheReclaimedBucketAndThePit
open Catalog

def words : List String := ["אמר", "רבינא", "זאת", "אומרת", "המכסה", "בורו", "בדליו", "של", "חבירו", "ובא", "בעל", "דלי", "ונטל", "דליו", "חייב", "בעל", "הבור"]

abbrev liable (pitOwner : Nat) (taken damage : Bool) : Option Nat := if taken && damage then some pitOwner else none

theorem textualCase (pit bucket : Nat) (distinct : pit ≠ bucket) :
    ((words.drop 4).take 5 = ["המכסה", "בורו", "בדליו", "של", "חבירו"] ∧
     (words.drop 9).take 5 = ["ובא", "בעל", "דלי", "ונטל", "דליו"]) ∧
    (liable pit true true ≠ some bucket) := by
  refine ⟨by decide, ?_⟩
  simp [liable, distinct]

theorem consequence (t d : Bool) :
    ((words.drop 14).take 3 = ["חייב", "בעל", "הבור"]) ∧
    (liable 0 t d = some 0 ↔ t = true ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases d <;> decide

end Talmud.TheReclaimedBucketAndThePit
