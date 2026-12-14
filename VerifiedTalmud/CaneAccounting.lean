import VerifiedTalmud.Catalog

namespace Talmud.CaneAccounting
open Catalog

/- SOURCE: Nedarim 25a:4–6.
MODELING: Compare a snapshot of possession at the oath with an assessment of value retained. The latter is a comparison only, not a ruling on discharge of the debt. -/

def snapshot (debt : Nat) (held : Nat) := debt≤held

def settled (debt : Nat) (retained : Nat) := debt≤retained

theorem temporaryCoverage (debt : Nat) (held : Nat) (retained : Nat) : held=debt → retained=0 → (snapshot debt held ∧ ¬settled debt retained ↔ 0<debt) := by
  unfold snapshot settled at *
  grind

theorem shortfallSize (debt : Nat) (held : Nat) (retained : Nat) : snapshot debt held → debt-retained≤held-retained := by
  unfold snapshot at *
  grind

end Talmud.CaneAccounting
