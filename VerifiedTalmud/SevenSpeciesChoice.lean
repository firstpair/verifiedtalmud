import VerifiedTalmud.Catalog

namespace Talmud.SevenSpeciesChoice
open Catalog

/- SOURCE: Berakhot 40b:13.
MODELING: Compare counts of eligible first choices among present foods. Listed counts items of the seven species. Model Rabbi Yehuda as restricting the choice to listed items when any are present and the Sages as allowing all. -/

def priority (p : Person) (listed : Nat) (otherFoods : Nat) (acceptable : Nat) := p=«rabbi-yehudah-b-ilai» ∧ ((listed=0 ∧ acceptable=otherFoods) ∨ (0<listed ∧ acceptable=listed))

def free (listed : Nat) (otherFoods : Nat) (acceptable : Nat) := acceptable=listed+otherFoods

theorem mixedSelection (listed : Nat) (otherFoods : Nat) (acceptable : Nat) : priority «rabbi-yehudah-b-ilai» listed otherFoods acceptable → (¬free listed otherFoods acceptable ↔ 0<listed ∧ 0<otherFoods) := by
  unfold priority free at *
  grind

theorem numberExcluded (listed : Nat) (otherFoods : Nat) (acceptable : Nat) : priority «rabbi-yehudah-b-ilai» listed otherFoods acceptable → 0<listed → listed+otherFoods-acceptable=otherFoods := by
  unfold priority at *
  grind

end Talmud.SevenSpeciesChoice
