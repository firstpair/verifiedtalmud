import VerifiedTalmud.Catalog

namespace Talmud.ObserveAndHear
open Catalog

/- SOURCE: Menachot 81b:15.
MODELING: Read the two clauses cumulatively. Compare material performance and compliance with Rava’s additional admonition against habitual use of this wording. -/

def performance (p : Person) (offering : Prop) (loaves : Prop) := p=abaye ∧ offering ∧ loaves

def admonition (p : Person) (offering : Prop) (loaves : Prop) (habit : Prop) := p=rava ∧ offering ∧ loaves ∧ ¬habit

theorem addedDemand (offering : Prop) (loaves : Prop) (habit : Prop) : performance abaye offering loaves ∧ ¬admonition rava offering loaves habit ↔ offering ∧ loaves ∧ habit := by
  unfold performance admonition at *
  grind

theorem sharedFailure (offering : Prop) (loaves : Prop) (habit : Prop) : ¬habit → (¬performance abaye offering loaves ∧ ¬admonition rava offering loaves habit ↔ ¬offering ∨ ¬loaves) := by
  unfold performance admonition at *
  grind

end Talmud.ObserveAndHear
