import VerifiedTalmud.Catalog

namespace Talmud.DoorsPrerequisite
open Catalog
set_option autoImplicit false

def validity (p : Person) (t o : Nat) (v : Prop) := p=«shmuel-(amora)» ∧ ((v → o≤t))

theorem prior (t o r : Nat) (v : Prop) (x : validity «shmuel-(amora)» t o v) (h : t≤r) (y : r<o) : ¬v ∧ t<o := by
  unfold validity at *
  grind

theorem first_upper_bound (t o r : Nat) (v : Prop) (x : validity «shmuel-(amora)» t o v) (h : v) (y : r<t) : (o≤r ∧ o<t ∨ r<o ∧ o≤t) ∧ ¬(t<o) := by
  unfold validity at *
  grind

end Talmud.DoorsPrerequisite
