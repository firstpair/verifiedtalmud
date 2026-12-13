import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Metzia 6:1:4. Ila limits replacement charges to the wage. Is that the daily or hourly amount?
MODEL: Compare both possible caps with actual additional costs, assuming threatened loss and no available substitutes at the original terms.
-/
namespace Talmud.CompletionCeilings
open Catalog

def charge (v : Person) (cost cap : Nat) :=
  if v = «rabbi-ila-jerusalem» then min cost cap else cost

theorem separate (c h d : Nat) (hd : h≤d) :
    charge «rabbi-ila-jerusalem» c h < charge «rabbi-ila-jerusalem» c d ↔ h<c ∧ h<d := by
  simp [charge]; omega

theorem excess (c h d : Nat) (hd : h≤d) :
    charge «rabbi-ila-jerusalem» c d - charge «rabbi-ila-jerusalem» c h =
      min (c-h) (d-h) := by
  simp [charge]; omega

end Talmud.CompletionCeilings
