import VerifiedTalmud.Catalog

namespace Talmud.InterestAndHeirs
open Catalog

/- SOURCE: Bava Kamma 112a:2–3.
MODELING: Represent Rami's inference from nonreturn and Rava's distinction that the command addresses the father alone. In the countermodel a nonpurchaser owes only if personally addressed. -/

def inference (p : Person) (owes : Prop) (purchaseLike : Prop) := p=«rami-b-hama» ∧ (¬owes → purchaseLike)

def answer (p : Person) (owes : Prop) (purchaseLike : Prop) (addressed : Prop) := p=rava ∧ ¬addressed ∧ (owes ↔ addressed ∧ ¬purchaseLike)

theorem countercase (owes : Prop) (purchaseLike : Prop) (addressed : Prop) : answer rava owes purchaseLike addressed → ¬purchaseLike → ¬owes ∧ ¬inference «rami-b-hama» owes purchaseLike := by
  unfold inference answer at *
  grind

theorem costOfGeneralization (owes : Prop) (purchaseLike : Prop) (addressed : Prop) : answer rava owes purchaseLike addressed → (inference «rami-b-hama» owes purchaseLike ↔ purchaseLike) := by
  unfold inference answer at *
  grind

end Talmud.InterestAndHeirs
