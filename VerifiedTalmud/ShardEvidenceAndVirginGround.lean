import VerifiedTalmud.Catalog
/-! 8b:16. Treat solid rock separately as the baraita does. Ordinary earth must yield hard clumps and resist crumbling. Evidence of prior work changes the outcome precisely where texture alone would have qualified the ground. -/
namespace Talmud.ShardEvidenceAndVirginGround
open Catalog

def words : List String := ["ת\"ר", "איזוהי", "בתולת", "קרקע", "כל", "שמעלה", "רשושין", "ואין", "עפרה", "תיחוח", "נמצא", "בה", "חרס", "בידוע", "שנעבדה", "צונמא", "הרי", "זו", "בתולת", "קרקע"]

abbrev soil156 (clumps loose shard : Bool) := clumps && !loose && !shard

theorem textualCase (c l : Bool) :
    ((words.drop 4).take 6 = ["כל", "שמעלה", "רשושין", "ואין", "עפרה", "תיחוח"]) ∧
    (soil156 c l false = true ↔ c = true ∧ l = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases l <;> decide

theorem consequence (c l : Bool) :
    ((words.drop 10).take 5 = ["נמצא", "בה", "חרס", "בידוע", "שנעבדה"]) ∧
    (soil156 c l false ≠ soil156 c l true ↔ c = true ∧ l = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases l <;> decide

end Talmud.ShardEvidenceAndVirginGround
