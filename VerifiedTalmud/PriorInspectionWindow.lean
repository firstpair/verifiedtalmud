import VerifiedTalmud.Catalog
/-! 4b:5. Compare the extremes in paragraph 5 with the two caps in paragraphs 6–8. Units are hours. -/
namespace Talmud.PriorInspectionWindow
open Catalog

def lookback (v : Option Person) (elapsed : Nat) :=
  if v = some «shammai» then 0 else if v = some «hillel» then elapsed else min elapsed 24

theorem bounds (d : Nat) :
    lookback (some «shammai») d ≤ lookback none d ∧ lookback none d ≤ lookback (some «hillel») d := by
  have h : «hillel» ≠ «shammai» := by decide
  simp [lookback,h]
  omega

theorem strict (d : Nat) :
    lookback (some «shammai») d < lookback none d ∧ lookback none d < lookback (some «hillel») d ↔ 24 < d := by
  have h : «hillel» ≠ «shammai» := by decide
  simp [lookback,h]
  omega

theorem examples : lookback none 72 = 24 ∧ lookback none 3 = 3 := by decide

end Talmud.PriorInspectionWindow
