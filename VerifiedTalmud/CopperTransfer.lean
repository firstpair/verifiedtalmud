import VerifiedTalmud.Catalog

namespace Talmud.CopperTransfer
open Catalog

/- SOURCE: Bava Metzia 55b:7–8.
MODELING: Test the equal-value condition in Sheshet’s two-stage redemption example. Silver denotes one sacred sela among the two. Final counts value on the chosen coin. -/

def exchange (p : Person) (silver : Nat) (copper : Nat) (final : Nat) := p=«rav-sheshet» ∧ silver=copper ∧ copper=final

theorem conservation (silver : Nat) (copper : Nat) (final : Nat) : exchange «rav-sheshet» silver copper final → silver>0 → final=silver ∧ final<2*silver := by
  unfold exchange at *
  grind

theorem noPartialBridge (silver : Nat) (copper : Nat) (final : Nat) : silver=final → copper<silver → ¬exchange «rav-sheshet» silver copper final ∧ copper<final := by
  unfold exchange at *
  grind

end Talmud.CopperTransfer
