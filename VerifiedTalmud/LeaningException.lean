import VerifiedTalmud.Catalog

namespace Talmud.LeaningException
open Catalog

/- SOURCE: Berakhot 13b:22–25.
MODELING: Restrict to the reclining context. The response singles out Yohanan’s physical difficulty. Do not infer an unrestricted general exception. -/

def observed (p : Person) (leaning : Prop) (difficulty : Prop) := p=«rabbi-yochanan-b-napacha» ∧ leaning ∧ difficulty

def ordinarySleep (leaning : Prop) := leaning

theorem ordinaryContrast (leaning : Prop) (difficulty : Prop) : ordinarySleep leaning ∧ ¬observed «rabbi-yochanan-b-napacha» leaning difficulty ↔ leaning ∧ ¬difficulty := by
  unfold observed ordinarySleep at *
  grind

theorem necessityOfQualification (leaning : Prop) (difficulty : Prop) : observed «rabbi-yochanan-b-napacha» leaning difficulty → ordinarySleep leaning := by
  unfold observed ordinarySleep at *
  grind

end Talmud.LeaningException
