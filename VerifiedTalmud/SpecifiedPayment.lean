import VerifiedTalmud.Catalog

namespace Talmud.SpecifiedPayment
open Catalog

/- SOURCE: Avodah Zarah 63a:8–11.
MODELING: Apply Hisda’s distinction to the conditional collateral example. Assume the designated asset is already present and acquisition prerequisites hold. Model a deadline inclusive of its last day. -/

def assigned (p : Person) (specific : Prop) (paid : Nat) (cutoff : Nat) := p=«rav-chisda» ∧ (specific ∧ cutoff<paid)

theorem criterion (specific : Prop) (paid : Nat) (cutoff : Nat) : assigned «rav-chisda» specific paid cutoff ∧ ¬assigned «rav-chisda» specific paid (cutoff+1) ↔ specific ∧ paid=cutoff+1 := by
  unfold assigned at *
  grind

theorem consequence (specific : Prop) (paid : Nat) (cutoff : Nat) (h : cutoff<paid) : ¬assigned «rav-chisda» specific paid cutoff ↔ ¬specific := by
  unfold assigned at *
  grind

end Talmud.SpecifiedPayment
