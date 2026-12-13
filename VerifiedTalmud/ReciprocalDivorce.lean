import VerifiedTalmud.Catalog

namespace Talmud.ReciprocalDivorce
open Catalog

/- SOURCE: Jerusalem Talmud Kiddushin 1:1:15.
MODELING: Limit the question to formal divorce among the nations. Distinguish the two possibilities in the first report from the narrower teaching transmitted by Yohanan of Sepphoris. -/

def options (husband : Prop) (wife : Prop) := (husband ∧ wife) ∨ (¬husband ∧ ¬wife)

def noneGiven (p : Person) (husband : Prop) (wife : Prop) := p=«rebbi-johanan-from-sepphoris» ∧ ¬husband ∧ ¬wife

theorem singleTest (husband : Prop) (wife : Prop) : options husband wife → (noneGiven «rebbi-johanan-from-sepphoris» husband wife ↔ ¬wife) := by
  unfold options noneGiven at *
  grind

theorem discardedAlternative (husband : Prop) (wife : Prop) : options husband wife ∧ ¬noneGiven «rebbi-johanan-from-sepphoris» husband wife ↔ husband ∧ wife := by
  unfold options noneGiven at *
  grind

end Talmud.ReciprocalDivorce
