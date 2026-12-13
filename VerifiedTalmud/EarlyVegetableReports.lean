import VerifiedTalmud.Catalog

namespace Talmud.EarlyVegetableReports
open Catalog

/- SOURCE: Berakhot 44b:14–16.
MODELING: Separate the conversation restriction proposed by the others from Mar Zutra's own abstention rule. Early means before the stated four-hour mark. Track conformity to the reported sayings only. -/

def social (early : Prop) (othersAte : Prop) (spoke : Prop) := early ∧ othersAte → ¬spoke

def personal (p : Person) (early : Prop) (ate : Prop) := p=«mar-zutra» ∧ (early → ¬ate)

theorem noContradiction (early : Prop) (othersAte : Prop) (spoke : Prop) (ate : Prop) : early → othersAte → spoke → (personal «mar-zutra» early ate ∧ ¬social early othersAte spoke ↔ ¬ate) := by
  unfold social personal at *
  grind

theorem differentSubjects (early : Prop) (othersAte : Prop) (spoke : Prop) : early → ¬spoke → social early othersAte spoke ∧ personal «mar-zutra» early False ∧ ¬personal «mar-zutra» early True := by
  unfold social personal at *
  grind

end Talmud.EarlyVegetableReports
