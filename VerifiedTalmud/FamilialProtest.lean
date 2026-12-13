import VerifiedTalmud.Catalog

namespace Talmud.FamilialProtest
open Catalog

/- SOURCE: Sotah 13b:9.
MODELING: Rav’s explanation of Joseph’s designation in his lifetime. Associate the reproach with hearing the expression without protest. -/

def reason (p : Person) (heard : Prop) (protested : Prop) (reproach : Prop) := p=rav ∧ (heard → ¬protested → reproach)

def caseFacts (p : Person) (heard : Prop) (protested : Prop) := p=«joseph» ∧ heard ∧ ¬protested

theorem reportEntailsReproach (heard : Prop) (protested : Prop) (reproach : Prop) : reason rav heard protested reproach → caseFacts «joseph» heard protested → reproach := by
  unfold reason caseFacts at *
  grind

theorem absenceOfReproach (heard : Prop) (protested : Prop) (reproach : Prop) : reason rav heard protested reproach → heard → ¬reproach → protested ∧ ¬caseFacts «joseph» heard protested := by
  unfold reason caseFacts at *
  grind

end Talmud.FamilialProtest
