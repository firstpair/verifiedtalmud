import VerifiedTalmud.Catalog
/-! 2a:12–15. New spring only. Model Meir and Judah on a formerly irrigated field whose original spring has dried up, following Abaye. Keep the unresolved extension to an established spring out of the domain. -/
namespace Talmud.ReplacementSpring
open Catalog

def permits (p : Person) (irrigated lost : Prop) :=
  p = «rabbi-meir» ∨ (p = «rabbi-yehudah-b-ilai» ∧ irrigated ∧ lost)
theorem middle (i l : Prop) : (permits «rabbi-elazar-b-azaryah» i l → permits «rabbi-yehudah-b-ilai» i l) ∧
    (permits «rabbi-yehudah-b-ilai» i l → permits «rabbi-meir» i l) := by
  simp [permits, show «rabbi-elazar-b-azaryah» ≠ «rabbi-meir» by decide, show «rabbi-elazar-b-azaryah» ≠ «rabbi-yehudah-b-ilai» by decide]
theorem separates (i l : Prop) : (permits «rabbi-yehudah-b-ilai» i l ↔ permits «rabbi-meir» i l) ↔ i ∧ l := by
  simp [permits, show «rabbi-yehudah-b-ilai» ≠ «rabbi-meir» by decide]
theorem identify (p : Person) (permit : permits p True True) (deny : ¬permits p False True) :
    p = «rabbi-yehudah-b-ilai» := permit.elim (fun h => False.elim (deny (.inl h))) (fun h => h.1)

end Talmud.ReplacementSpring
