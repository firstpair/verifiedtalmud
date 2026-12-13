import VerifiedTalmud.Catalog

namespace Talmud.FlourException
open Catalog

/- SOURCE: Menachot 101a:14–16.
MODELING: The two reports for Oshaya are kept as alternatives. Consider the ordinary purity criterion and Elazar’s specific exception for a sinner’s meal offering before consecration in a vessel. -/

def redeem (p : Person) (impure sinner liberal : Prop) :=
 impure ∨ (p=«rabbi-elazar-b-pedat» ∧ sinner) ∨ (p=«rabbi-oshaya» ∧ liberal)

theorem adds (i s : Prop) : redeem «rabbi-elazar-b-pedat» i s False ∧ ¬redeem «rabbi-oshaya» i s False ↔ ¬i ∧ s := by
  have ne : «rabbi-elazar-b-pedat»≠«rabbi-oshaya» := by decide
  unfold redeem; grind

theorem more (i s : Prop) : redeem «rabbi-oshaya» i s True ∧ ¬redeem «rabbi-elazar-b-pedat» i s True ↔ ¬i ∧ ¬s := by
  have ne : «rabbi-elazar-b-pedat»≠«rabbi-oshaya» := by decide
  unfold redeem; grind

end Talmud.FlourException
