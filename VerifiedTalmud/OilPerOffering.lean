import VerifiedTalmud.Catalog
/-! 89a:9–10. DISPUTE Oil in log units for an offering measured in tenths of an ephah. -/
namespace Talmud.OilPerOffering
open Catalog

def oil (p : Option Person) (n : Nat) :=
  if p = some «rabbi-nehemiyah» ∨ p = some «rabbi-eliezer-b-hyrcanus» then 1 else n

theorem sameAmount (n : Nat) :
    (oil none n = oil (some «rabbi-nehemiyah») n ∧ oil none n = oil (some «rabbi-eliezer-b-hyrcanus») n) ↔ n = 1 := by
  simp [oil]

theorem largestGap (n : Nat) (h : n ≤ 60) :
    oil none n - oil (some «rabbi-nehemiyah») n ≤ 59 ∧
    (oil none n - oil (some «rabbi-eliezer-b-hyrcanus») n = 59 ↔ n = 60) := by
  simp [oil]; omega

end Talmud.OilPerOffering
