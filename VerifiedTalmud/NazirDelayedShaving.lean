import VerifiedTalmud.Catalog

namespace Talmud.NazirDelayedShaving
open Catalog

/- SOURCE: Nazir 44b:1–2.
MODELING: Akiva distinguishes purification by completed days from purification depending on shaving followed by sunset. Compare earliest offering dates when shaving occurs on day seven or eight, assuming other requirements complete. -/

def nazir (p : Person) (shaved : Nat) (day : Nat) := p=Person.akiva ∧ 8≤day ∧ shaved≤day

def other (shaved : Nat) (day : Nat) := shaved<day

theorem oneDaySeparation (shaved : Nat) (day : Nat) : 7≤shaved → shaved≤8 → (¬(nazir Person.akiva shaved day ↔ other shaved day) ↔ shaved=8 ∧ day=8) := by
  unfold nazir other at *
  grind

theorem sameEarliestDate (day : Nat) : nazir Person.akiva 7 day ↔ nazir Person.akiva 8 day := by
  unfold nazir at *
  grind

end Talmud.NazirDelayedShaving
