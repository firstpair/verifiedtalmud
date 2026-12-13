import VerifiedTalmud.Catalog

namespace Talmud.ThreePartyClaim
open Catalog

/- SOURCE: Bava Batra 148a:2.
MODELING: Assume the qualifying instruction and three-party presence in Rav’s example. Model assignment of the whole hundred-dinar debt with no new borrowing, repayments or fees. -/

def transfer (p : Person) (original recipient collected : Nat) :=
 p=rav ∧ original=0 ∧ recipient+collected=100

theorem total (o r c : Nat) (h : transfer rav o r c) : o+r+c=100 ∧ r=100-c := by
  unfold transfer at *
  grind

theorem limit (o r c x : Nat) (h : transfer rav o r c) : transfer rav o (r-x) (c+x) ↔ x≤r := by
  unfold transfer at *
  grind

end Talmud.ThreePartyClaim
