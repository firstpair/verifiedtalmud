import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 18a:8. Ben Azzai on two watchers traveling in a boat and the ordinary alternating arrangement.
MODEL: Two uninterrupted prayer intervals beginning at or after zero. Under the ordinary rule the second waits for the first. Under the boat exception they may coincide.
-/
namespace Talmud.VesselWatch
open Catalog

def feasible (v : Person) (boat : Bool) (a b limit : Nat) :=
  if v = «shimon-b-azzai» ∧ boat then max a b ≤ limit else a+b ≤ limit

theorem diagnostic (a b t : Nat) :
    (feasible «shimon-b-azzai» true a b t ∧ ¬ feasible «shimon-b-azzai» false a b t) ↔
      a ≤ t ∧ b ≤ t ∧ t < a+b := by
  simp [feasible]; omega

theorem gain (a b : Nat) :
    a+b - max a b = min a b := by omega

theorem strict (a b : Nat) :
    (∃ t, feasible «shimon-b-azzai» true a b t ∧ ¬ feasible «shimon-b-azzai» false a b t)
    ↔ 0 < a ∧ 0 < b := by
  simp only [diagnostic]
  constructor
  · rintro ⟨t,h⟩; omega
  · intro h; exact ⟨max a b,by omega⟩

end Talmud.VesselWatch
