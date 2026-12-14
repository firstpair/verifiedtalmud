import VerifiedTalmud.Catalog

namespace Talmud.FestivalRecipientsInterpretation
open Catalog

/- SOURCE: Pesachim 47a:6–7.
MODELING: Model the two exclusions alone. Passing one screen confers no independent authority to bake. -/

def firstScreen (temple : Prop) := ¬temple

def otherScreen (p : Person) (foreign : Prop) := p=«abba-shaul» ∧ ¬foreign

theorem agreementCases (temple : Prop) (foreign : Prop) : (firstScreen temple ↔ otherScreen «abba-shaul» foreign) ↔ (temple ↔ foreign) := by
  unfold firstScreen otherScreen at *
  grind

theorem roomForTempleUse (temple : Prop) (foreign : Prop) : otherScreen «abba-shaul» foreign ∧ ¬firstScreen temple ↔ temple ∧ ¬foreign := by
  unfold firstScreen otherScreen at *
  grind

end Talmud.FestivalRecipientsInterpretation
