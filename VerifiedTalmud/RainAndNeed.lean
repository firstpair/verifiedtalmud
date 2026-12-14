import VerifiedTalmud.Catalog

namespace Talmud.RainAndNeed
open Catalog

/- SOURCE: Bava Metzia 85a:8.
MODELING: Use the reported period of Rabbi’s suffering as a counterexample to equating lack of need for rain with lack of water. Water denotes the reported filled cavity. -/

def account (p : Person) (period : Prop) (needed : Prop) (water : Prop) := p=rabi ∧ (period → ¬needed ∧ water)

theorem refutedImplication (period : Prop) (needed : Prop) (water : Prop) : account rabi period needed water → period → ¬(water → needed) := by
  unfold account at *
  grind

theorem evidentialLimit (period : Prop) (needed : Prop) (water : Prop) : account rabi False False True ∧ account rabi True False True ∧ (account rabi period needed water → ¬water → ¬period) := by
  unfold account at *
  grind

end Talmud.RainAndNeed
