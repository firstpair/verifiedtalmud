import VerifiedTalmud.Catalog

namespace Talmud.ThirtiethDayFitness
open Catalog

/- SOURCE: Sanhedrin 12b:8–9.
MODELING: Compare Shmuel's bar on day thirty of Adar when eligible for Nisan with waiting for actual designation. Track this obstacle alone. -/

def fitness (p : Person) (day : Nat) (declared : Prop) (eligible : Prop) := p=«shmuel-(amora)» ∧ (declared ∨ day=30 ∧ eligible)

def actual (declared : Prop) := declared

theorem newRestriction (day : Nat) (declared : Prop) (eligible : Prop) : ¬(fitness «shmuel-(amora)» day declared eligible ↔ actual declared) ↔ day=30 ∧ eligible ∧ ¬declared := by
  unfold fitness actual at *
  grind

theorem priorDay (day : Nat) (declared : Prop) (eligible : Prop) : ¬fitness «shmuel-(amora)» day declared eligible → fitness «shmuel-(amora)» (day+1) declared eligible → day=29 ∧ eligible ∧ ¬declared := by
  unfold fitness at *
  grind

end Talmud.ThirtiethDayFitness
