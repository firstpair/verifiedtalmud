import VerifiedTalmud.Catalog

namespace Talmud.EarlierAcceptance
open Catalog

/- SOURCE: Jerusalem Talmud Berakhot 4:1:11.
MODELING: Rabbi Berekhiah was observed reading after three hours. Test the proposed earlier acceptance within the time, using hour boundaries with three included. -/

def reconciliation (p : Person) (recited : Nat) (accepted : Nat) := p=«rabbi-berekhyah» ∧ 3<recited ∧ accepted≤3

theorem distinctOccasions (recited : Nat) (accepted : Nat) : reconciliation «rabbi-berekhyah» recited accepted → accepted<recited ∧ recited-3≤recited-accepted := by
  unfold reconciliation at *
  grind

theorem smallestInterval (recited : Nat) (accepted : Nat) : reconciliation «rabbi-berekhyah» recited accepted → recited=accepted+1 → accepted=3 ∧ recited=4 := by
  unfold reconciliation at *
  grind

end Talmud.EarlierAcceptance
