import VerifiedTalmud.Catalog

namespace Talmud.SilverCurrencyConstraints
open Catalog

/- SOURCE: Ketubot 110b:22.
MODELING: Apply Eleazar's coin wording and Pappa's manufacturing premise about small silver change. Restrict the test to items proposed for a silver payment. -/

def wording (p : Person) (silver : Prop) (coin : Prop) := p=«rabbi-elazar-b-pedat» ∧ silver ∧ coin

def mint (p : Person) (silver : Prop) (coin : Prop) (small : Prop) := p=«rav-pappa» ∧ (coin ∧ small → ¬silver)

theorem remainingForm (silver : Prop) (coin : Prop) (small : Prop) : wording «rabbi-elazar-b-pedat» silver coin ∧ mint «rav-pappa» silver coin small ↔ silver ∧ coin ∧ ¬small := by
  unfold wording mint at *
  grind

theorem whyWordingMatters (silver : Prop) (coin : Prop) (small : Prop) : mint «rav-pappa» silver coin small → silver → small → ¬coin ∧ ¬wording «rabbi-elazar-b-pedat» silver coin := by
  unfold wording mint at *
  grind

end Talmud.SilverCurrencyConstraints
