import VerifiedTalmud.Catalog

namespace Talmud.RecalledFirstCount
open Catalog

/- SOURCE: Yoma 55a:15–16.
MODELING: For an arbitrary series of subsequent acts, each either accompanied or unaccompanied by recall of the first. Only compliance with Yohanan's reading is considered. No decision on retrospective validity follows from the reason alone. -/

def series (actions : Nat) (mentions : Nat) (missing : Nat) := actions=mentions+missing

def recount (p : Person) (missing : Nat) := p=«rabbi-yochanan-b-napacha» ∧ missing=0

theorem aRepeatedFirstCount (actions : Nat) (mentions : Nat) (missing : Nat) : series actions mentions missing → (recount «rabbi-yochanan-b-napacha» missing ↔ actions=mentions) := by
  unfold series recount at *
  grind

theorem noRecoveryByAppending (extra : Nat) (actions mentions missing : Nat) : mentions<actions → series (actions+extra) (mentions+extra) missing → ¬recount «rabbi-yochanan-b-napacha» missing := by
  unfold series recount at *
  grind

end Talmud.RecalledFirstCount
