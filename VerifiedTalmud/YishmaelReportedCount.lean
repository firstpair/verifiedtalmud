import VerifiedTalmud.Catalog
/-! 45a:17–18. RECONSTRUCTION Arithmetic of the reported traditional enumeration only, without an anatomical assertion. -/
namespace Talmud.YishmaelReportedCount
open Catalog

def contribution (p : Person) : Nat := if p = «rabbi-elazar-b-pedat» ∨ p = «rabbi-yehoshua-b-hananyah» then 2 else 0
def proposed (p : Person) (base : Nat) := if p = «rabbi-yishmael-b-elisha» then base+2+2 else base

theorem baseline (n : Nat) : proposed «rabbi-yishmael-b-elisha» n = 252 ↔ n = 248 := by simp [proposed]

theorem decomposition (n : Nat) :
    proposed «rabbi-yishmael-b-elisha» n = n + contribution «rabbi-elazar-b-pedat» + contribution «rabbi-yehoshua-b-hananyah» ∧
    n + contribution «rabbi-elazar-b-pedat» < proposed «rabbi-yishmael-b-elisha» n := by
  simp [proposed,contribution]

end Talmud.YishmaelReportedCount
