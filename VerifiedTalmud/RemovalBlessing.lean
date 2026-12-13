import VerifiedTalmud.Catalog

namespace Talmud.RemovalBlessing
open Catalog

/- SOURCE: Jerusalem Talmud Berakhot 2:3:7.
MODELING: Count Jacob bar Idi’s stated formulas once per corresponding act. Compare an interpretation grounding the removal blessing with a Passover reading that removes this basis only. -/

def full (p : Person) (arm : Nat) (head : Nat) (removed : Nat) (total : Nat) := p=«rabbi-yaakov-b-idi» ∧ total=arm+head+removed

theorem twoActs (arm : Nat) (total : Nat) : full «rabbi-yaakov-b-idi» arm arm arm total → total=3*arm := by
  unfold full at *
  grind

theorem agreementBoundary (arm : Nat) (head : Nat) (removed : Nat) (total : Nat) : full «rabbi-yaakov-b-idi» arm head removed total → (total=arm+head ↔ removed=0) := by
  unfold full at *
  grind

end Talmud.RemovalBlessing
