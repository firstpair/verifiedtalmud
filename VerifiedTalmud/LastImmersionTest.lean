import VerifiedTalmud.Catalog

namespace Talmud.LastImmersionTest
open Catalog

/- SOURCE: Yoma 88a:6–8.
MODELING: Use the explicit Yose son of Yehuda attribution for the final-immersion sufficiency claim. Test a schedule with a single immersion at the end against a separate on-time demand, leaving other conditions fixed. -/

def finalOnly (p : Person) (lastTime : Nat) (immersion : Nat) := p=«rabbi-yose-b-yehudah» ∧ immersion=lastTime

def onTime (due : Nat) (immersion : Nat) := immersion=due

theorem earlierDemands (due : Nat) (lastTime : Nat) (immersion : Nat) : due≤lastTime → finalOnly «rabbi-yose-b-yehudah» lastTime immersion → (¬onTime due immersion ↔ due<lastTime) := by
  unfold finalOnly onTime at *
  grind

theorem multipleOccasions (due : Nat) (lastTime : Nat) (immersion : Nat) : finalOnly «rabbi-yose-b-yehudah» lastTime immersion → ∀ other, due≠other → ¬(onTime due immersion ∧ onTime other immersion) := by
  unfold finalOnly onTime at *
  grind

end Talmud.LastImmersionTest
