import VerifiedTalmud.Catalog

namespace Talmud.OrdinaryPredation
open Catalog

/- SOURCE: Bava Kamma 16b:7–9.
MODELING: Naḥman bar Yitzḥak separates the two ordinary animal behaviors for full damages. Store denotes taking for later, routine denotes ordinary feeding. -/

def ordinaryPredation (p : Person) (store : Prop) (routine : Prop) (ate : Prop) := p=«rav-nahman-b-yitzhak» ∧ (store ∨ (routine ∧ ate))

theorem criterion (store : Prop) (routine : Prop) : ordinaryPredation «rav-nahman-b-yitzhak» store routine True ∧ ¬ordinaryPredation «rav-nahman-b-yitzhak» store routine False ↔ routine ∧ ¬store := by
  unfold ordinaryPredation at *
  grind

theorem consequence (store : Prop) (routine : Prop) (ate : Prop) (h : ordinaryPredation «rav-nahman-b-yitzhak» store routine ate) (a : ¬ate) : store := by
  unfold ordinaryPredation at *
  grind

end Talmud.OrdinaryPredation
