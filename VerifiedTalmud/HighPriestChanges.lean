import VerifiedTalmud.Catalog
/-! 32b:2–5. COUNT Gold is true and white is false. Include the initial immersion separately from later changes. -/
namespace Talmud.HighPriestChanges
open Catalog

def garments (p : Person) : List Bool :=
  if p = «rabi» then [true,false,true,false,true] else []
def changes (p : Person) := (garments p).zip (garments p).tail

theorem balance : (changes «rabi»).count (true,false) = 2 ∧
    (changes «rabi»).count (false,true) = 2 ∧ (changes «rabi»).length = 4 := by decide

theorem totals : 1 + (changes «rabi»).length = 5 ∧
    2 * (1 + (changes «rabi»).length) = 10 := by decide

end Talmud.HighPriestChanges
