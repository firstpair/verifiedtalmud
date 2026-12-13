import VerifiedTalmud.Catalog

namespace Talmud.KnowledgeCases
open Catalog

/- SOURCE: Jerusalem Talmud Shevuot 1:3:2.
MODELING: Compare only the two stated filters on inadvertent cases in the discussion. The Ammi report from Reish Lakish excludes cases carrying an offering, while the analogy transmitted in Zeira’s name requires such a liability. Their functions differ. -/

def included (via source : Person) (due : Prop) :=
  via = «rabbi-ammi» ∧ source = «rabbi-shimon-b-lakish» ∧ ¬ due
def suspendedClass (source : Person) (due : Prop) :=
  source = «rav-zera» ∧ due

theorem partition (d : Prop) :
    (included «rabbi-ammi» «rabbi-shimon-b-lakish» d ∨ suspendedClass «rav-zera» d) ∧
    ¬ (included «rabbi-ammi» «rabbi-shimon-b-lakish» d ∧ suspendedClass «rav-zera» d) := by
  simp [included,suspendedClass]
  <;> grind

theorem cannotMerge (d : Prop) :
    ¬ (included «rabbi-ammi» «rabbi-shimon-b-lakish» d ↔ suspendedClass «rav-zera» d) := by
  simp [included,suspendedClass]
  <;> grind

end Talmud.KnowledgeCases
