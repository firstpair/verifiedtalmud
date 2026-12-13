import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 34a:7-8. Rabbi Yoḥanan and Reish Lakish differ on whether Elijah’s assurance of purity removes distraction’s defect.
MODEL: Fix the loss of attention. Clearance addresses that defect alone. Model Elijah as the passage’s hypothetical informant.
-/
namespace Talmud.ElijahResolution
open Catalog

def test (v : Person) (informant : Person) (assured : Prop) := v=«rabbi-yochanan-b-napacha» ∧ informant=«elijah» ∧ assured

theorem diagnosis (x : Prop) :
    (test «rabbi-yochanan-b-napacha» «elijah» x ∧ ¬test «rabbi-shimon-b-lakish» «elijah» x) ↔ x := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»,«elijah»] at * <;> grind

theorem residual (x : Prop) :
    (¬test «rabbi-yochanan-b-napacha» «elijah» x ∧ ¬test «rabbi-shimon-b-lakish» «elijah» x) ↔ ¬x := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»,«elijah»] at * <;> grind

end Talmud.ElijahResolution
