import VerifiedTalmud.Catalog

namespace Talmud.CisternTrees
open Catalog

/- SOURCE: Jerusalem Talmud Bava Batra 2:10:1.
MODELING: For separate plots, assume each owner acts on their own land. Only the cistern case is modeled. A prior cistern must be established, with unknown order coded separately. The initial distances are used as the comparison thresholds. -/

inductive Priority where | cistern | tree | uncertain
open Priority
def clearance (special : Bool) := if special then 50 else 25
def cut (special : Bool) (d : Nat) (order : Priority) :=
  d < clearance special ∧ order = cistern
def retain (p : Person) (inside : Prop) := p = «rabbi-yose-b-chalafta» ∧ inside

theorem disputed (special : Bool) (d : Nat) (o : Priority) :
    (cut special d o ∧ retain «rabbi-yose-b-chalafta» True) ↔
      o = cistern ∧ (d < 25 ∨ special = true ∧ d < 50) := by
  cases special <;> simp [cut,clearance,retain] <;> grind

theorem classification (d : Nat) :
    ((cut true d cistern ∧ retain «rabbi-yose-b-chalafta» True) ∧ ¬ cut false d cistern) ↔
    25 ≤ d ∧ d < 50 := by
  simp [cut,clearance,retain]
  <;> omega

theorem uncertainty (s : Bool) (d : Nat) :
    ¬ cut s d uncertain ∧ (cut s d cistern ↔ d < clearance s) := by
  simp [cut]

end Talmud.CisternTrees
