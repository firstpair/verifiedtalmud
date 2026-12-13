import VerifiedTalmud.Catalog

namespace Talmud.InclineAndRest
open Catalog

/- SOURCE: Jerusalem Talmud Eruvin 10:6:6.
MODELING: Use the stated ten handbreadths over three cubits as a fixed case in Eleazar’s report. The reply supplies a separate necessary width for effective rest. -/

def incline (p : Person) (rise : Nat) (run : Nat) := p=«rabbi-elazar-b-pedat» ∧ rise=10 ∧ run=3

def passes (rise : Nat) (run : Nat) (width : Nat) (rested : Prop) := rise=10 ∧ run=3 ∧ rested ∧ 4≤width

theorem independentIssue (rise : Nat) (run : Nat) (width : Nat) (rested : Prop) : rested → (¬passes rise run width rested ↔ ¬incline «rabbi-elazar-b-pedat» rise run ∨ width<4) := by
  unfold incline passes at *
  grind

theorem edgeRepair (rise : Nat) (run : Nat) (width : Nat) (rested : Prop) : incline «rabbi-elazar-b-pedat» rise run → (¬passes rise run width rested ∧ passes rise run (width+1) rested ↔ rested ∧ width=run) := by
  unfold incline passes at *
  grind

end Talmud.InclineAndRest
