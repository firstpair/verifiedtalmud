import VerifiedTalmud.Catalog

namespace Talmud.FurtherLeaven
open Catalog

/- SOURCE: Menachot 56b:2.
MODELING: Yohanan’s report counts additional leavening as independently culpable. Count disjoint single and double sequences with both acts otherwise qualifying. -/

def furtherLeaven (p : Person) (singles : Nat) (pairs : Nat) (acts : Nat) := p=«rabbi-yochanan-b-napacha» ∧ (acts=singles+2*pairs)

theorem criterion (singles : Nat) (pairs : Nat) (acts : Nat) (h : furtherLeaven «rabbi-yochanan-b-napacha» singles pairs acts) : acts-(singles+pairs)=pairs := by
  unfold furtherLeaven at *
  grind

theorem consequence (singles : Nat) (pairs : Nat) (acts : Nat) (h : furtherLeaven «rabbi-yochanan-b-napacha» singles pairs acts) : 2*(singles+pairs)-acts=singles := by
  unfold furtherLeaven at *
  grind

end Talmud.FurtherLeaven
