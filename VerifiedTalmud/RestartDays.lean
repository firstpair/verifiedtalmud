import VerifiedTalmud.Catalog

namespace Talmud.RestartDays
open Catalog

/- SOURCE: Jerusalem Talmud Nazir 6:6:2.
MODELING: Use the opening explanation with immersion on day seven. Compare Rabbi and Yose son of Judah, leaving the later revisions and repeated impurity separate. -/

def actual (p : Person) (offering : Nat) (day : Nat) := p=rabi ∧ offering≤day

def haircut (p : Person) (shave : Nat) (day : Nat) := p=«rabbi-yose-b-yehudah» ∧ shave≤day

theorem distinctInterval (shave : Nat) (offering : Nat) (day : Nat) : shave=7 → offering=8 → (haircut «rabbi-yose-b-yehudah» shave day ∧ ¬actual rabi offering day ↔ day=7) := by
  unfold actual haircut at *
  grind

theorem simultaneousStart (shave : Nat) (offering : Nat) (day : Nat) : ¬(actual rabi offering day ↔ haircut «rabbi-yose-b-yehudah» shave day) → shave≠offering ∧ (day≥shave ∨ day≥offering) := by
  unfold actual haircut at *
  grind

end Talmud.RestartDays
