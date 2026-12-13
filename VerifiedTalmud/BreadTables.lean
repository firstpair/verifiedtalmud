import VerifiedTalmud.Catalog

namespace Talmud.BreadTables
open Catalog

/- SOURCE: Jerusalem Talmud Shekalim 6:3:1–2.
MODELING: Model the silver variant as changing only the incoming bread table. The objection about heating bears on this table, not the silver table by the ramp. The two attributions are reports, not independent observations. -/

def marble (silver : Bool) := 8 + 1 + (if silver then 0 else 1 : Nat)
def silverCount (silver : Bool) := 1 + (if silver then 1 else 0 : Nat)
def accepts (p : Person) (silver : Bool) :=
  (p = «rabbi-shmuel-b-yitzhak» ∨ p = «rabbi-yochanan-b-napacha») ∧ silver = false

theorem invariant (s : Bool) :
    marble s + silverCount s + 2 = 13 ∧ 0 < silverCount s := by
  cases s <;> decide +revert

theorem oneSilver (s : Bool) :
    accepts «rabbi-shmuel-b-yitzhak» s ↔ silverCount s = 1 := by
  cases s <;> simp [accepts,silverCount]

theorem tenMarble (s : Bool) :
    accepts «rabbi-yochanan-b-napacha» s ↔ marble s = 10 := by
  cases s <;> simp [accepts,marble]

theorem materials (s t : Bool)
    (a : accepts «rabbi-shmuel-b-yitzhak» s)
    (b : ¬ accepts «rabbi-yochanan-b-napacha» t) :
    silverCount t = silverCount s + 1 ∧ marble s = marble t + 1 := by
  rw [oneSilver] at a
  rw [tenMarble] at b
  cases s <;> cases t <;> simp [silverCount, marble] at *

end Talmud.BreadTables
