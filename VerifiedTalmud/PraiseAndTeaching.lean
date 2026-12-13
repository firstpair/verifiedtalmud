import VerifiedTalmud.Catalog

namespace Talmud.PraiseAndTeaching
open Catalog

/- SOURCE: Makkot 10a:17.
MODELING: Use the public teaching analogy in Eleazar's reading. Complete marks the ability to convey the whole, fit the required qualification, and teaches actual instruction. Test the bridge from fact to fitness separately. -/

def criterion (p : Person) (complete : Prop) (fit : Prop) := p=«rabbi-elazar-b-pedat» ∧ (fit → complete)

def appointment (fit : Prop) (teaches : Prop) := teaches → fit

theorem implicationForSelection (complete : Prop) (fit : Prop) (teaches : Prop) : criterion «rabbi-elazar-b-pedat» complete fit → appointment fit teaches → ¬complete → ¬fit ∧ ¬teaches := by
  unfold criterion appointment at *
  grind

theorem limitOfACredential (complete : Prop) : complete → criterion «rabbi-elazar-b-pedat» complete True ∧ appointment True False ∧ appointment True True := by
  unfold criterion appointment at *
  grind

end Talmud.PraiseAndTeaching
