import VerifiedTalmud.Catalog
/-! 28b:1. Use the preceding stipulation taking effect one hour before death. In minute units a person alive now could die within the next hour, placing the present in the affected interval. The prospective window is disjoint from past death and contains exactly the next sixty whole-minute possibilities. This describes the concern without predicting death. -/
namespace Talmud.TwoTemporalDoubtsAboutDeath
open Catalog

def words : List String := ["שמא", "מת", "לא", "חיישינן", "שמא", "ימות", "חיישינן"]

abbrev window170 (now death : Nat) := now < death ∧ death ≤ now+60

theorem textualCase (n : Nat) :
    ((words.drop 0).take 7 = ["שמא", "מת", "לא", "חיישינן", "שמא", "ימות", "חיישינן"]) ∧
    (window170 n (n+60) ∧ ¬ window170 n (n+61)) := by
  refine ⟨by decide, ?_⟩
  unfold window170
  omega

theorem consequence (n d : Nat) :
    ((words.drop 4).take 3 = ["שמא", "ימות", "חיישינן"]) ∧
    (window170 n d ↔ ¬ d ≤ n ∧ d-n ≤ 60) := by
  refine ⟨by decide, ?_⟩
  unfold window170
  omega

end Talmud.TwoTemporalDoubtsAboutDeath
