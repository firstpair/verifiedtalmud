import VerifiedTalmud.Catalog
/-! 4a:10. Local custom. Palm and laurel partitions. -/
namespace Talmud.PalmBranchPartitions
open Catalog

def words : List String := ["הכל", "כמנהג", "המדינה:", "הכל", "לאתויי", "מאי", "לאתויי", "אתרא", "דנהיגי", "בהוצא", "ודפנא:"]

abbrev followsCustom3508 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 3 = ["הכל", "כמנהג", "המדינה:"]) ∧
    (followsCustom3508 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 5 = ["לאתויי", "אתרא", "דנהיגי", "בהוצא", "ודפנא:"]) ∧
    (followsCustom3508 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PalmBranchPartitions
