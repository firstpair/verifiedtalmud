import VerifiedTalmud.Catalog

namespace Talmud.CraftEnhancement
open Catalog

/- SOURCE: Bava Kamma 98b:16–19.
MODELING: Use the English explanation of the wood-value recovery. Compare only the added value at stake in Asi’s distinction, leaving his identity open. -/

def assessment (materials : Nat) (gain : Nat) (due : Nat) (existing : Prop) := (existing ∧ due=materials+gain) ∨ (¬existing ∧ due=materials)

theorem distinctiveAmount (materials : Nat) (gain : Nat) (due : Nat) (existing : Prop) : assessment materials gain due existing → (due=materials+gain ↔ existing ∨ gain=0) := by
  unfold assessment at *
  grind

theorem shortfall (materials : Nat) (gain : Nat) (due : Nat) (existing : Prop) : assessment materials gain due existing → ¬existing → materials+gain-due=gain := by
  unfold assessment at *
  grind

end Talmud.CraftEnhancement
