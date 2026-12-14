import VerifiedTalmud.Catalog

namespace Talmud.ShewbreadAdvance
open Catalog

/- SOURCE: Menachot 100b:4–5.
MODELING: Count days inclusively as in the Mishnah. Advance counts consecutive festival days preceding Sabbath which move baking earlier under the first position. -/

def schedule (days : Nat) (advance : Nat) := advance≤2 ∧ days=9+advance

theorem rangeAndEndpoints (days : Nat) (advance : Nat) : schedule days advance → (10<days ↔ advance=2) := by
  unfold schedule at *
  grind

theorem uniqueRecovery (days : Nat) (advance : Nat) : schedule days advance → ∀ a : Nat, schedule days a ↔ a=advance := by
  unfold schedule at *
  grind

end Talmud.ShewbreadAdvance
