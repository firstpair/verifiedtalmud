import VerifiedTalmud.Catalog
/-! 4:6:2. SOURCE two rooms in the unqualified sale. Compare the named exclusion with the storekeeper’s room in the earlier list. -/
namespace Talmud.BathhouseRooms
open Catalog

inductive Room where
  | attendant
  | keeper
  deriving DecidableEq

def convey (p : Person) (room : Room) := p = «rabbi-shimon-b-elazar» ∧ room = .attendant

theorem distinctRooms (r s : Room) : convey «rabbi-shimon-b-elazar» r ∧ ¬ convey «rabbi-shimon-b-elazar» s ↔
    r = .attendant ∧ s = .keeper := by
  cases r <;> cases s <;> simp [convey]

theorem contrast : ¬ convey «rabbi-shimon-b-elazar» .keeper ∧ convey «rabbi-shimon-b-elazar» .attendant := by simp [convey]

end Talmud.BathhouseRooms
