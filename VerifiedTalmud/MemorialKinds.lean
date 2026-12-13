import VerifiedTalmud.Catalog

namespace Talmud.MemorialKinds
open Catalog

/- SOURCE: Berakhot 54b:7–9.
MODELING: Separate the memorial of Moses and the wall from the judgment blessing for the pillar of salt. Compare sets of sights without assuming exclusive formulas at a single place. -/

def sights (p : Person) (rock : Prop) (salt : Prop) (wall : Prop) (occasion : Prop) (judgment : Prop) := p=«moses» ∧ (occasion ↔ rock ∨ salt ∨ wall) ∧ (judgment ↔ salt)

theorem excludingTragedy (rock : Prop) (salt : Prop) (wall : Prop) (occasion : Prop) (judgment : Prop) : sights «moses» rock salt wall occasion judgment → ¬judgment → (occasion ↔ rock ∨ wall) := by
  unfold sights at *
  grind

theorem distinctTrigger (rock : Prop) (salt : Prop) (wall : Prop) (occasion : Prop) (judgment : Prop) : sights «moses» rock salt wall occasion judgment → ¬rock → ¬wall → (occasion ↔ judgment) := by
  unfold sights at *
  grind

end Talmud.MemorialKinds
