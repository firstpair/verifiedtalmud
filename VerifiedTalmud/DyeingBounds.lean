import VerifiedTalmud.Catalog

namespace Talmud.DyeingBounds
open Catalog

/- SOURCE: Bava Metzia 78b:3.
MODELING: Extend Yehuda's two strict cases by their common value at equality. -/

def payout (p : Person) (gain : Nat) (cost : Nat) (payment : Nat) := p=«rabbi-yehudah-b-ilai» ∧ ((gain≤cost ∧ payment=gain) ∨ (cost≤gain ∧ payment=cost))

theorem jointCeiling (gain : Nat) (cost : Nat) (payment : Nat) : payout «rabbi-yehudah-b-ilai» gain cost payment → ∀ n, (n≤payment ↔ n≤gain ∧ n≤cost) := by
  unfold payout at *
  grind

theorem lossVersusCost (gain : Nat) (cost : Nat) (payment : Nat) : payout «rabbi-yehudah-b-ilai» gain cost payment → cost-payment=cost-gain := by
  unfold payout at *
  grind

end Talmud.DyeingBounds
