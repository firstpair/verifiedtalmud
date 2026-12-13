import VerifiedTalmud.Catalog

namespace Talmud.HeirsOath
open Catalog

/- SOURCE: Shevuot 48a:12.
MODELING: Count completed anniversaries before the twenty-fifth in Oshaya’s objection. Distinguish a time-eligible claim with a previous oath from a purported inherited oath obligation. -/

def challenge (p : Person) (n : Nat) (already : Prop) := p=«rav-hoshaya» ∧ n<25 ∧ ¬already

theorem gap (n : Nat) : challenge «rav-hoshaya» n False ∧ ¬challenge «rav-hoshaya» n True ↔ n<25 := by
  unfold challenge at *
  grind

theorem edge (n : Nat) (a : Prop) : challenge «rav-hoshaya» n a ∧ ¬challenge «rav-hoshaya» (n+1) a ↔ n=24 ∧ ¬a := by
  unfold challenge at *
  grind

end Talmud.HeirsOath
