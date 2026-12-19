import VerifiedTalmud.Catalog
/-! 8b:8. The passage lists measures, prices and wages. Assume a valid local agreement and a breach in any of these three domains. A departure from the adopted terms is required. The model tests the power to enforce such a fine, leaving its size open. -/
namespace Talmud.TownMeasuresAndEnforcement
open Catalog

def words : List String := ["ורשאין", "בני", "העיר", "להתנות", "על", "המדות", "ועל", "השערים", "ועל", "שכר", "פועלים", "ולהסיע", "על", "קיצתן"]

inductive Subject where
  | measures | prices | wages
  deriving DecidableEq
def fineAuthorized (_ : Subject) (adopted breached : Bool) := adopted && breached

theorem textualCase (s : Subject) :
    ((words.drop 0).take 11 = ["ורשאין", "בני", "העיר", "להתנות", "על", "המדות", "ועל", "השערים", "ועל", "שכר", "פועלים"]) ∧
    (fineAuthorized s true true = true) := by
  refine ⟨by decide, ?_⟩
  rfl

theorem consequence (s : Subject) (a b : Bool) :
    ((words.drop 11).take 3 = ["ולהסיע", "על", "קיצתן"]) ∧
    (fineAuthorized s a b = true ↔ a = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  simp [fineAuthorized]

end Talmud.TownMeasuresAndEnforcement
