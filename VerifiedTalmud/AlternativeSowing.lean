import VerifiedTalmud.Catalog

namespace Talmud.AlternativeSowing
open Catalog

/- SOURCE: Moed Katan 11b:6.
MODELING: Model the objections to Yehuda as availability of a later sowing for the plowed field or a different crop for the flax field. Test loss of opportunity only. -/

def proposal (p : Person) (plowed : Prop) (flax : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (plowed ∨ flax)

def loss (plowed : Prop) (flax : Prop) (late : Prop) (alternate : Prop) := (plowed ∧ ¬late) ∨ (flax ∧ ¬alternate)

theorem eliminatingBothLossArguments (plowed : Prop) (flax : Prop) (late : Prop) (alternate : Prop) : proposal «rabbi-yehudah-b-ilai» plowed flax → (¬loss plowed flax late alternate ↔ (plowed → late) ∧ (flax → alternate)) := by
  unfold proposal loss at *
  grind

theorem whichAlternativeMatters (plowed : Prop) (flax : Prop) (late : Prop) (alternate : Prop) : proposal «rabbi-yehudah-b-ilai» plowed flax → late → ¬alternate → (loss plowed flax late alternate ↔ flax) := by
  unfold proposal loss at *
  grind

end Talmud.AlternativeSowing
