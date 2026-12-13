import VerifiedTalmud.Catalog

namespace Talmud.ScrollScoring
open Catalog

/- SOURCE: Megillah 16b:15.
MODELING: The same scoring requirement is reported under alternative attributions to Tanhum and Assi. Count each line once, assuming complete scoring is needed. -/

def complete (p : Person) (lines : Nat) (scored : Nat) := (p=«rabbi-tanchum» ∨ p=«rabbi-assi») ∧ scored=lines

def account (lines : Nat) (scored : Nat) (missing : Nat) := lines=scored+missing

theorem noOmissions (lines : Nat) (scored : Nat) (missing : Nat) : account lines scored missing → (complete «rabbi-tanchum» lines scored ↔ missing=0) := by
  unfold complete account at *
  grind

theorem repairAmount (lines : Nat) (scored : Nat) (missing : Nat) : account lines scored missing → complete «rabbi-assi» lines (scored+missing) ∧ (∀ n : Nat, n<missing → ¬complete «rabbi-assi» lines (scored+n)) := by
  unfold complete account at *
  grind

end Talmud.ScrollScoring
