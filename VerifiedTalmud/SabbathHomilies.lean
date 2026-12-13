import VerifiedTalmud.Catalog

namespace Talmud.SabbathHomilies
open Catalog

/- SOURCE: Shabbat 119b:6.
MODELING: Compare Rav's and Abaye's only-if statements for Jerusalem as homiletic implications. The predicates belong to the cited readings, with no empirical claim. -/

def first (p : Person) (fire : Prop) (desecrated : Prop) := p=rav ∧ (fire → desecrated)

def second (p : Person) (desecrated : Prop) (ruin : Prop) := p=abaye ∧ (ruin → desecrated)

theorem jointExclusion (fire : Prop) (desecrated : Prop) (ruin : Prop) : first rav fire desecrated → second abaye desecrated ruin → ¬desecrated → ¬(fire ∨ ruin) := by
  unfold first second at *
  grind

theorem differentExplananda (desecrated : Prop) : desecrated → first rav True desecrated ∧ second abaye desecrated False ∧ first rav False desecrated ∧ second abaye desecrated True := by
  unfold first second at *
  grind

end Talmud.SabbathHomilies
