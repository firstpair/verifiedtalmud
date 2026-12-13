import VerifiedTalmud.Catalog

namespace Talmud.VirginityListCriteria
open Catalog

/- SOURCE: Niddah 8b:13.
MODELING: Compare the two proposed filters on the list of three. Interpret each as a selection test in isolation without treating either as an exhaustive taxonomy. -/

def plain (p : Person) (qualifier : Prop) := p=«rav-nahman-b-yitzhak» ∧ ¬qualifier

def act (p : Person) (action : Prop) := p=«rav-sheshet-b-rav-idi» ∧ action

theorem discriminatingFeatures (qualifier : Prop) (action : Prop) : ¬(plain «rav-nahman-b-yitzhak» qualifier ↔ act «rav-sheshet-b-rav-idi» action) ↔ (qualifier ↔ action) := by
  unfold plain act at *
  grind

theorem interpretingOmission (qualifier : Prop) (action : Prop) : ¬plain «rav-nahman-b-yitzhak» qualifier ∧ ¬act «rav-sheshet-b-rav-idi» action ↔ qualifier ∧ ¬action := by
  unfold plain act at *
  grind

end Talmud.VirginityListCriteria
