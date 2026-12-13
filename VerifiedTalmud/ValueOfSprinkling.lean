import VerifiedTalmud.Catalog

namespace Talmud.ValueOfSprinkling
open Catalog

/- SOURCE: Pesachim 20b:20.
MODELING: Use Shmuel's figures from Hiyya for equal log units. This tests economic significance for the comparison and leaves the separate issue of new wine open. -/

def budget (p : Person) (drinking : Nat) (sprinkling : Nat) (coins : Nat) := p=«shmuel-(amora)» ∧ coins=drinking+2*sprinkling

theorem reallocation (drinking : Nat) (sprinkling : Nat) (coins : Nat) : budget «shmuel-(amora)» drinking sprinkling coins → ∀ n : Nat, budget «shmuel-(amora)» n (sprinkling+1) coins → n+2=drinking := by
  unfold budget at *
  grind

theorem valueVersusVolume (drinking : Nat) (sprinkling : Nat) (coins : Nat) : budget «shmuel-(amora)» drinking sprinkling coins → coins-(drinking+sprinkling)=sprinkling := by
  unfold budget at *
  grind

end Talmud.ValueOfSprinkling
