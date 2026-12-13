import VerifiedTalmud.Catalog

namespace Talmud.SynagogueTen
open Catalog

/- SOURCE: Berakhot 6b:5.
MODELING: Yohanan’s observation is tied to the moment of arrival. Compare two hypothetical arrival times with a change of attendance between them. -/

def shortage (p : Person) (present : Nat) := p=«rabbi-yochanan-b-napacha» ∧ present<10

theorem finalArrival (present : Nat) : shortage «rabbi-yochanan-b-napacha» present ∧ ¬shortage «rabbi-yochanan-b-napacha» (present+1) ↔ present=9 := by
  unfold shortage at *
  grind

theorem netChange (present : Nat) (arriving : Nat) (leaving : Nat) : ¬shortage «rabbi-yochanan-b-napacha» present → shortage «rabbi-yochanan-b-napacha» (present+arriving-leaving) → arriving<leaving := by
  unfold shortage at *
  grind

end Talmud.SynagogueTen
