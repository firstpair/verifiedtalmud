import VerifiedTalmud.Catalog
import VerifiedTalmud.BenefitCombinesAcrossThreeYears
/-! 18b:19. Use half-perutot as units. The alternative explanation preserves an incomplete first act, so each act falls short separately but the two reach the threshold. In the limited model reset an already full measure at Yom Kippur. The preceding monetary explanation is separate. -/
namespace Talmud.AtonementAtTheFullMeasure
open Catalog

def words : List String := ["ואיבעית", "אימא", "כי", "מכפר", "יוה\"כ", "על", "כוליה", "שיעורא", "על", "פלגא", "דשיעורא", "לא", "מכפר"]

abbrev carry1662 (a : Nat) := if a < 2 then a else 0
abbrev combine1662 (a b : Nat) := Talmud.BenefitCombinesAcrossThreeYears.misuseLiable (carry1662 a) b

theorem textualCase  :
    ((words.drop 8).take 5 = ["על", "פלגא", "דשיעורא", "לא", "מכפר"]) ∧
    (combine1662 1 0 = false ∧ combine1662 0 1 = false ∧ combine1662 1 1 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Nat) :
    ((words.drop 5).take 8 = ["על", "כוליה", "שיעורא", "על", "פלגא", "דשיעורא", "לא", "מכפר"]) ∧
    (b < 2 → (combine1662 a b = true ↔ a = 1 ∧ b = 1)) := by
  refine ⟨by decide, ?_⟩
  simp [combine1662, carry1662, Talmud.BenefitCombinesAcrossThreeYears.misuseLiable]
  split <;> omega

end Talmud.AtonementAtTheFullMeasure
