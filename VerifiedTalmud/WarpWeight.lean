import VerifiedTalmud.Catalog

namespace Talmud.WarpWeight
open Catalog

/- SOURCE: Chullin 138a:1–2.
MODELING: Use the forty-sela maneh cited as precedent and its quarter for a warp ball. Compare the opening sixty in weight alone, without converting weight into diameter. -/

def data (maneh : Nat) (ball : Nat) (comparison : Nat) := maneh=40 ∧ 4*ball=maneh ∧ comparison=60

theorem ballEquivalent (maneh : Nat) (ball : Nat) (comparison : Nat) : data maneh ball comparison → comparison=maneh+2*ball := by
  unfold data at *
  grind

theorem combinedComparison (maneh : Nat) (ball : Nat) (comparison : Nat) : data maneh ball comparison → 2*comparison=3*maneh ∧ 6*ball=comparison := by
  unfold data at *
  grind

end Talmud.WarpWeight
