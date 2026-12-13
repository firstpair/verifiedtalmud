import VerifiedTalmud.Catalog

namespace Talmud.BindingIsPreparation
open Catalog

/- SOURCE: Sukkah 33b:4–5.
MODELING: Represent the rejected inference from initial exclusion. Binding plus actual designation would trigger rejection on the stringent hypothesis. Mere preparation does not. -/

def stringent (bound : Prop) (designates : Prop) (unfit : Prop) (rejected : Prop) (fitLater : Prop) := (bound ∧ designates ∧ unfit → rejected) ∧ (rejected → ¬fitLater)

theorem reconstructionFromLaterValidity (bound : Prop) (designates : Prop) (unfit : Prop) (rejected : Prop) (fitLater : Prop) : stringent bound designates unfit rejected fitLater → bound → unfit → fitLater → ¬designates ∧ ¬rejected := by
  unfold stringent at *
  grind

theorem whyNoProofFollows  : stringent True False True False True ∧ ¬∃ r : Prop, stringent True True True r True := by
  unfold stringent at *
  grind

end Talmud.BindingIsPreparation
