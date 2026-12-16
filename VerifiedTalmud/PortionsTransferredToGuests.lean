import VerifiedTalmud.Catalog
/-! 40a:8. Without transfer the suggested distinction leaves the underlying question of the guest’s boundary open. Under this answer, vesting the portions in the guests makes their boundary decisive regardless of the ordinary case. -/
namespace Talmud.PortionsTransferredToGuests
open Catalog

def words : List String := ["ואיבעית", "אימא", "זכה", "שאני"]

abbrev follows532 (transfer otherwiseGuest : Bool) := transfer || otherwiseGuest

theorem textualCase (g : Bool) :
    ((words.drop 0).take 2 = ["ואיבעית", "אימא"]) ∧
    (follows532 false g = g) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (g : Bool) :
    ((words.drop 2).take 2 = ["זכה", "שאני"]) ∧
    (follows532 true g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.PortionsTransferredToGuests
