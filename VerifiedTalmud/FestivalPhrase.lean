import VerifiedTalmud.Catalog

namespace Talmud.FestivalPhrase
open Catalog

/- SOURCE: Kiddushin 65a:5–6.
MODELING: Rava distinguishes two ordinary meanings of the Passover phrase. Represent each as an exclusive endpoint, at festival entry or exit, with start preceding end. -/

def separates (p : Person) (start : Nat) (finish : Nat) (time : Nat) := p=rava ∧ (start≤time ∧ time<finish)

theorem criterion (start : Nat) (finish : Nat) (time : Nat) (h : start<finish) : separates rava start finish start ∧ (separates rava start finish time → start≤time) := by
  unfold separates at *
  grind

theorem consequence (start : Nat) (finish : Nat) (time : Nat) (h : separates rava start finish time) : ¬separates rava start finish (time+1) ↔ time+1=finish := by
  unfold separates at *
  grind

end Talmud.FestivalPhrase
