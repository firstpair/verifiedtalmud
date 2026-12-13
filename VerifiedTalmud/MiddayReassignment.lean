import VerifiedTalmud.Catalog

namespace Talmud.MiddayReassignment
open Catalog

/- SOURCE: Bava Metzia 77a:4–5.
MODELING: Represent difficulty on one ordered scale. Rava permits assigning comparable or easier tasks. Keep the Mehoza full-wage explanation separate. -/

def assign (p : Person) (original : Nat) (nextJob : Nat) := p=rava ∧ nextJob≤original

theorem sequentialReduction (original : Nat) (nextJob : Nat) (third : Nat) : assign rava original nextJob → assign rava nextJob third → assign rava original third := by
  unfold assign at *
  grind

theorem reversibleChange (original : Nat) (nextJob : Nat) : assign rava original nextJob ∧ assign rava nextJob original ↔ original=nextJob := by
  unfold assign at *
  grind

end Talmud.MiddayReassignment
