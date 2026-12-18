import VerifiedTalmud.Catalog
/-! 89b:1. The flag says whether he claims to have divorced her. I divorced her and paid her contract. -/
namespace Talmud.IDivorcedHerAndPaid
open Catalog

def words : List String := ["יכול", "למימר", "גירשתיה", "ונתתי", "לה", "כתובתה"]

abbrev believed2919 (claimsDivorce : Bool) : Bool := claimsDivorce

theorem textualCase  :
    ((words.drop 0).take 2 = ["יכול", "למימר"]) ∧
    (believed2919 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 4 = ["גירשתיה", "ונתתי", "לה", "כתובתה"]) ∧
    (believed2919 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.IDivorcedHerAndPaid
