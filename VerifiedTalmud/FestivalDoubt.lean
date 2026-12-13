import VerifiedTalmud.Catalog

namespace Talmud.FestivalDoubt
open Catalog

/- SOURCE: Beitzah 4b:6–8.
MODELING: Rav allows the egg on the other Diaspora festival day. Compare the double stringency attributed to Rav Asi under uncertainty. Leave the two catalog identities of Asi unresolved. Model the two actions as opposite consequences of certainty about one sanctity. -/

def certain (one forbids separates : Prop) := (forbids ↔ one) ∧ (separates ↔ ¬one)
def egg (p : Person) (forbids : Prop) := p=rav ∧ ¬forbids

theorem distinctDays (o f s : Prop) (h : certain o f s) (k : egg rav f) : ¬o ∧ s := by
  unfold certain egg at *
  grind

theorem bothStrict (o f s : Prop) (h : certain o f s) (k : egg rav f) : ¬∃ t, certain t (¬f) s := by
  unfold certain egg at *
  grind

end Talmud.FestivalDoubt
