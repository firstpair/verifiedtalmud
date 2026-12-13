import VerifiedTalmud.Catalog
/-! 38b:9. CLASSIFICATION Distinguish the one-pot and two-pot stoves and the two directions of division. -/
namespace Talmud.PotPlaces
open Catalog

def remains (p : Person) (places : Nat) (across : Bool) :=
  p = «rabbi-yose-b-chanina» ∧ places = 2 ∧ across = true

theorem direction (n : Nat) :
    (remains «rabbi-yose-b-chanina» n true ∧ ¬remains «rabbi-yose-b-chanina» n false) ↔ n = 2 := by simp [remains]

theorem bothPure (n : Nat) (h : n = 1 ∨ n = 2) :
    (∀ b, ¬remains «rabbi-yose-b-chanina» n b) ↔ n = 1 := by
  rcases h with rfl|rfl <;> simp [remains]

end Talmud.PotPlaces
