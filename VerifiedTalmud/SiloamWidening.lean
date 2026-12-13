import VerifiedTalmud.Catalog

namespace Talmud.SiloamWidening
open Catalog

/- SOURCE: Arakhin 10b:16.
MODELING: Shimon ben Gamliel’s account. Treat renewed flow as a return to the old rate following the English explanation. No general hydraulics. -/

def trial (p : Person) (small : Nat) (wide : Nat) (flow : Nat) (less : Nat) (restored : Nat) := p=«rabban-shimon-b-gamliel-(ii)» ∧ small<wide ∧ less<flow ∧ restored=flow

theorem failedMonotonicity (small : Nat) (wide : Nat) (flow : Nat) (less : Nat) (restored : Nat) : trial «rabban-shimon-b-gamliel-(ii)» small wide flow less restored → ¬(small≤wide → flow≤less) := by
  unfold trial at *
  grind

theorem recoveredDeficit (small : Nat) (wide : Nat) (flow : Nat) (less : Nat) (restored : Nat) : trial «rabban-shimon-b-gamliel-(ii)» small wide flow less restored → restored-less=flow-less ∧ 0<restored-less := by
  unfold trial at *
  grind

end Talmud.SiloamWidening
