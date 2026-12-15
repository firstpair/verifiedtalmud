import VerifiedTalmud.Catalog
/-! 15a:1. In the described seizure case classify assets by availability, leaving collection priority aside. Produce can be collected only from free assets here. -/
namespace Talmud.RecoveryOfPrincipalAndProduceAfterSeizure
open Catalog

def words : List String := ["שנטלוה", "מסיקין", "בא", "נגזל", "לגבות", "קרן", "גובה", "מנכסים", "משועבדים", "בא", "נגזל", "לגבות", "פירות", "גובה", "מנכסים", "בני", "חורין"]

abbrev accessible (principal free : Bool) := principal || free

theorem textualCase (f : Bool) :
    ((words.drop 2).take 7 = ["בא", "נגזל", "לגבות", "קרן", "גובה", "מנכסים", "משועבדים"]) ∧
    (accessible true f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f : Bool) :
    ((words.drop 9).take 8 = ["בא", "נגזל", "לגבות", "פירות", "גובה", "מנכסים", "בני", "חורין"]) ∧
    (accessible true f ≠ accessible false f ↔ f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.RecoveryOfPrincipalAndProduceAfterSeizure
