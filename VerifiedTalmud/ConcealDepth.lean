import VerifiedTalmud.Catalog

namespace Talmud.ConcealDepth
open Catalog

/- SOURCE: Pesachim 31b:9.
MODELING: Compare Ashi’s smell and sight distinction under the concluding one-handbreadth estimate for money. Use integer handbreadths. No identity is assumed for the closing reporter. -/

def covered (p : Person) (odor : Bool) (d : Nat) := p=«rav-ashi» ∧ (if odor then 3 else 1)≤d

theorem gap (d : Nat) : covered «rav-ashi» false d ∧ ¬covered «rav-ashi» true d ↔ d=1 ∨ d=2 := by
  simp [covered] <;> omega

theorem shift (d : Nat) : covered «rav-ashi» true (d+2) ↔ covered «rav-ashi» false d := by
  simp [covered] <;> omega

end Talmud.ConcealDepth
