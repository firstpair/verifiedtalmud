import VerifiedTalmud.Catalog

namespace Talmud.SingleCast
open Catalog

/- SOURCE: Berakhot 22a:13.
MODELING: Yoshiah’s necessary condition for liability. Use unique event numbers for the three seeds, assuming all three are sown. -/

def condition (p : Person) (wheat : Nat) (barley : Nat) (pit : Nat) (liable : Prop) := p=«rabbi-yoshiah» ∧ (liable → wheat=barley ∧ barley=pit)

theorem pairwiseOverlap (wheat : Nat) (barley : Nat) (pit : Nat) (liable : Prop) : condition «rabbi-yoshiah» wheat barley pit liable → wheat=barley → wheat≠pit → ¬liable := by
  unfold condition at *
  grind

theorem noSufficiency (wheat : Nat) : condition «rabbi-yoshiah» wheat wheat wheat False ∧ condition «rabbi-yoshiah» wheat wheat wheat True := by
  unfold condition at *
  grind

end Talmud.SingleCast
