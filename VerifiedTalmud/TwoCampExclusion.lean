import VerifiedTalmud.Catalog

namespace Talmud.TwoCampExclusion
open Catalog

/- SOURCE: Nazir 45a:3–5.
MODELING: Model the proposed extension to the Levitical camp by Abaye, whose name is parenthesized. Outer and inner refer to permission to enter each of the two domains in the question. -/

def base (lacking : Prop) (inner : Prop) := lacking → ¬inner

def analogy (p : Person) (lacking : Prop) (outer : Prop) (inner : Prop) := p=abaye ∧ ((lacking → ¬inner) → (lacking → ¬outer))

theorem sharedExclusion (lacking : Prop) (outer : Prop) (inner : Prop) : base lacking inner → analogy abaye lacking outer inner → lacking → ¬outer ∧ ¬inner := by
  unfold base analogy at *
  grind

theorem isolatingTheBridge (lacking : Prop) (outer : Prop) (inner : Prop) : lacking → outer → ¬inner → base lacking inner ∧ ¬analogy abaye lacking outer inner := by
  unfold base analogy at *
  grind

end Talmud.TwoCampExclusion
