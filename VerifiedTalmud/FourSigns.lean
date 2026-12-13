import VerifiedTalmud.Catalog

namespace Talmud.FourSigns
open Catalog

/- SOURCE: Chullin 66a:4–7.
MODELING: The school attributed to Ishmael requires all four signs despite the classificatory name. Count signs once each. The school is not identified with its founder. -/

def fourSigns (seen : Nat) (missing : Nat) (named : Prop) := seen+missing=4 ∧ named ∧ missing=0

theorem criterion (seen : Nat) (missing : Nat) (named : Prop) : fourSigns seen missing named ↔ seen=4 ∧ missing=0 ∧ named := by
  unfold fourSigns at *
  grind

theorem consequence (seen : Nat) (named : Prop) : fourSigns (seen+1) 0 named ↔ seen=3 ∧ named := by
  unfold fourSigns at *
  grind

end Talmud.FourSigns
