import VerifiedTalmud.Catalog

namespace Talmud.ClosestAltar
open Catalog

/- SOURCE: Zevachim 58b:1–2.
MODELING: Abstract Yosei’s paired proximity rules as minimizing distance to the inside among eligible outer locations shared by both directions. -/

def best (p : Person) (incoming : Nat) (outgoing : Nat) := p=«rabbi-yose-b-chalafta» ∧ incoming≤outgoing ∧ outgoing≤incoming

theorem sharedDistance (incoming : Nat) (outgoing : Nat) : best «rabbi-yose-b-chalafta» incoming outgoing → incoming=outgoing := by
  unfold best at *
  grind

theorem thirdSite (incoming : Nat) (outgoing : Nat) (distance : Nat) : best «rabbi-yose-b-chalafta» incoming outgoing → (distance<incoming ∨ distance<outgoing) → ¬(incoming≤distance) ∧ ¬(outgoing≤distance) := by
  unfold best at *
  grind

end Talmud.ClosestAltar
