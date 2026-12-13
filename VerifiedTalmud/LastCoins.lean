import VerifiedTalmud.Catalog

namespace Talmud.LastCoins
open Catalog

/- SOURCE: Pesachim 7a:14–15.
MODELING: Model Nahman bar Isaac’s unknown-last-use answer with Yose bar Judah’s majority criterion. Leave the tie and the other explanations open. Assume counts represent the relevant uses. -/

def ordinary (p : Person) (lastKnown : Prop) (common tithe : Nat) :=
 p=«rav-nahman-b-yitzhak» ∧ ¬lastKnown ∧ tithe<common

theorem edge (l : Prop) (a b : Nat) : ¬ordinary «rav-nahman-b-yitzhak» l a b ∧ ordinary «rav-nahman-b-yitzhak» l (a+1) b ↔ ¬l ∧ a=b := by
  unfold ordinary at *
  grind

theorem balance (l : Prop) (a b n : Nat) : ordinary «rav-nahman-b-yitzhak» l (a+n) (b+n) ↔ ordinary «rav-nahman-b-yitzhak» l a b := by
  unfold ordinary at *
  grind

end Talmud.LastCoins
