import VerifiedTalmud.Catalog

namespace Talmud.DoubleDerivation
open Catalog

/- SOURCE: Sanhedrin 76a:22–24.
MODELING: Model the anonymous answer to the competing use of the verse. Count one independent use per slot, granting two for the expanded form versus one for the short form. No identification of Ile’a required. -/

def fits (slots : Nat) (other : Nat) := other+1≤slots

theorem roomForBoth (slots : Nat) (other : Nat) : other=1 → slots≤2 → (fits slots other ↔ slots=2) := by
  unfold fits at *
  grind

theorem limitOfTheResponse (other : Nat) : 2≤other → ¬fits 2 other ∧ ∀ extra : Nat, (fits (2+extra) other ↔ other-1≤extra) := by
  unfold fits at *
  grind

end Talmud.DoubleDerivation
