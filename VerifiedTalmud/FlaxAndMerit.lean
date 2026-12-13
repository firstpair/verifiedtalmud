import VerifiedTalmud.Catalog

namespace Talmud.FlaxAndMerit
open Catalog

/- SOURCE: Chullin 86a:4–5.
MODELING: Test the answer to the objection about Hiyya's flax. Interpret protection as preventing damage only for the beneficiary group concerned. -/

def incident (p : Person) (damaged : Prop) := p=«rabbi-chiyya» ∧ damaged

def scope (others : Prop) (self : Prop) (damaged : Prop) := others ∧ (self → ¬damaged)

theorem boundaryOfTheReport (others : Prop) (self : Prop) (damaged : Prop) : incident «rabbi-chiyya» damaged → scope others self damaged → others ∧ ¬self := by
  unfold incident scope at *
  grind

theorem costOfUniversalizing (others : Prop) (self : Prop) (damaged : Prop) : scope others self damaged → (others → self) → ¬incident «rabbi-chiyya» damaged := by
  unfold incident scope at *
  grind

end Talmud.FlaxAndMerit
