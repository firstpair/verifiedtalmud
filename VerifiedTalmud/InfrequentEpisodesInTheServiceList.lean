import VerifiedTalmud.Catalog
/-! 44b:1. Restrict the service list to these two signs and the following episodic condition. Assume no episodes here. Count occurrences of the specified condition over the interval in the Mishnah, with the other two signs absent. -/
namespace Talmud.InfrequentEpisodesInTheServiceList
open Catalog

def words : List String := ["מתני׳", "דדין", "שוכבין", "כשל", "אשה", "כריסו", "צבה", "טיבורו", "יוצא", "נכפה", "אפילו", "אחת", "לימים", "רוח", "קצרה", "באה", "עליו", "המאושבן", "ובעל", "גבר:"]

abbrev listed (belly navel : Bool) (episodes : Nat) := belly = true ∨ navel = true ∨ 0 < episodes

theorem textualCase (b n : Bool) :
    ((words.drop 5).take 4 = ["כריסו", "צבה", "טיבורו", "יוצא"]) ∧
    (listed b n 0 ↔ b = true ∨ n = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases n <;> decide

theorem consequence (k : Nat) :
    ((words.drop 9).take 4 = ["נכפה", "אפילו", "אחת", "לימים"]) ∧
    (listed false false (k+1) ∧ ¬ listed false false 0) := by
  refine ⟨by decide, ?_⟩
  simp [listed]

end Talmud.InfrequentEpisodesInTheServiceList
