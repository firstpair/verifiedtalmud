import VerifiedTalmud.Catalog

namespace Talmud.GuardedEstate
open Catalog

/- SOURCE: Ketubot 81b:6–7.
MODELING: Distinguish Yosef’s inference from an unrestricted generalization. Use Abaye’s cited example as a test of the latter without reversing the local ruling. -/

def inference (p : Person) (forbidden valid : Prop) := p=«rav-yosef-b-chiyya» ∧ (forbidden → ¬valid)
def counter (p : Person) (forbidden valid : Prop) := p=abaye ∧ forbidden ∧ valid

theorem gap (f v : Prop) : counter abaye f v ↔ ¬inference «rav-yosef-b-chiyya» f v := by
  unfold inference counter at *
  grind

theorem distinctCases (a b : Prop) (h : inference «rav-yosef-b-chiyya» True a) (k : counter abaye True b) : ¬(a ↔ b) := by
  unfold inference counter at *
  grind

end Talmud.GuardedEstate
