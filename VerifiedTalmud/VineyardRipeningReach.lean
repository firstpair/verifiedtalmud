import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Maasrot 1:2:5. Yose ben Abun extends the connection for tithes to the whole vineyard after narrower readings about location.
MODEL: Compare effects of a ripe berry on another bunch, assuming a shared side implies a shared vineyard.
-/
namespace Talmud.VineyardRipeningReach
open Catalog

def test (v : Person) (broad ripe sameSide sameVineyard : Prop) := v=«rebbi-yose-b-rebbu-abun» ∧ ripe ∧ (sameSide → sameVineyard) ∧ (sameSide ∨ broad ∧ sameVineyard)

theorem criterion (r s v : Prop) :
    test «rebbi-yose-b-rebbu-abun» True r s v ∧ ¬test «rebbi-yose-b-rebbu-abun» False r s v ↔ r ∧ ¬s ∧ v := by
  simp [test] at * <;> grind

theorem boundary (r s : Prop) :
    test «rebbi-yose-b-rebbu-abun» True r s True ∧ ¬test «rebbi-yose-b-rebbu-abun» True r s False ↔ r := by
  simp [test] at * <;> grind

end Talmud.VineyardRipeningReach
