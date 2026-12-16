import VerifiedTalmud.Catalog
/-! 48a:1. In the answer to the difficulty on 47b two hairs suffice under this reading of the baraita. The proposed reconciliation preserves the initial distinction based on signs. -/
namespace Talmud.MinorAndTheAgeInquiry
open Catalog

def words : List String := ["לאתויי", "קטן", "פורח."]

abbrev admitted553 (signs _ageVerified : Bool) := signs

theorem textualCase (a : Bool) :
    ((words.drop 0).take 3 = ["לאתויי", "קטן", "פורח."]) ∧
    (admitted553 true a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Bool) :
    ((words.drop 0).take 3 = ["לאתויי", "קטן", "פורח."]) ∧
    (admitted553 false a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.MinorAndTheAgeInquiry
