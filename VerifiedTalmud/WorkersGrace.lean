import VerifiedTalmud.Catalog

namespace Talmud.WorkersGrace
open Catalog

/- SOURCE: Jerusalem Talmud Berakhot 6:1:23.
MODELING: Count the shortened formula as two blessings with Jerusalem included in the second. Either named exception restores four. -/

def schedule (count : Nat) (forFood : Prop) (joined : Prop) := ((forFood ∨ joined) ∧ count=4) ∨ (¬forFood ∧ ¬joined ∧ count=2)

theorem inferenceFromNumber (count : Nat) (forFood : Prop) (joined : Prop) : schedule count forFood joined → count<4 → ¬forFood ∧ ¬joined ∧ count=2 := by
  unfold schedule at *
  grind

theorem effectOfJoining (count : Nat) (forFood : Prop) : schedule count forFood False → ∀ n : Nat, schedule n forFood True → (n=count+2 ↔ ¬forFood) ∧ (n=count ↔ forFood) := by
  unfold schedule at *
  grind

end Talmud.WorkersGrace
