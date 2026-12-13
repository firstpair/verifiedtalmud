import VerifiedTalmud.Catalog

namespace Talmud.MixedStringencies
open Catalog

/- SOURCE: Chullin 43b:12–14.
MODELING: Represent the two abstract objections as separate predicates. Rava combines a strict threshold with the restrictive location classification. Each original view lacks one condition. -/

def mixed (p : Person) (threshold : Prop) (location : Prop) := p=rava ∧ threshold ∧ location

def first (p : Person) (threshold : Prop) (location : Prop) := p=rav ∧ threshold ∧ ¬location

def second (p : Person) (threshold : Prop) (location : Prop) := p=«shmuel-(amora)» ∧ ¬threshold ∧ location

theorem noSingleSupport (threshold : Prop) (location : Prop) : mixed rava threshold location → ¬first rav threshold location ∧ ¬second «shmuel-(amora)» threshold location := by
  unfold mixed first second at *
  grind

theorem preciselyThree (threshold : Prop) (location : Prop) : threshold ∨ location → (mixed rava threshold location ↔ ¬first rav threshold location ∧ ¬second «shmuel-(amora)» threshold location) := by
  unfold mixed first second at *
  grind

end Talmud.MixedStringencies
