import VerifiedTalmud.Catalog

namespace Talmud.AbayeAcceptanceTime
open Catalog

/- SOURCE: Shabbat 21b:2.
MODELING: Represent Abaye's actual later acceptance of the teaching under Yohanan's name and a counterfactual acceptance on first hearing. Use a fixed cutoff purely to test the distinction about early study. -/

def history (p : Person) (firstReport : Nat) (accepted : Nat) (reviewTime : Nat) := p=abaye ∧ firstReport<accepted ∧ accepted≤reviewTime

def youth (firstReport : Nat) (accepted : Nat) (cutoff : Nat) := firstReport≤cutoff ∧ ¬accepted≤cutoff

theorem extraLearningInterval (firstReport : Nat) (accepted : Nat) (reviewTime : Nat) : history abaye firstReport accepted reviewTime → reviewTime-firstReport=reviewTime-accepted+(accepted-firstReport) ∧ reviewTime-accepted<reviewTime-firstReport := by
  unfold history at *
  grind

theorem learningWithoutEarlyLearning (firstReport : Nat) (accepted : Nat) (reviewTime : Nat) (cutoff : Nat) : history abaye firstReport accepted reviewTime → (youth firstReport accepted cutoff ↔ firstReport≤cutoff ∧ cutoff<accepted) := by
  unfold history youth at *
  grind

end Talmud.AbayeAcceptanceTime
