import VerifiedTalmud.Catalog

namespace Talmud.SeparateVesselMinimum
open Catalog

/- SOURCE: Zevachim 93b:3–6.
MODELING: Compare the two undersized vessel portions with a pooled threshold. Rabbi Elazar is cited for the extension of nonconsecration to blood. -/

def small (p : Person) (first : Nat) (second : Nat) (minimum : Nat) := p=«rabbi-elazar-b-pedat» ∧ first<minimum ∧ second<minimum

def pool (first : Nat) (second : Nat) (minimum : Nat) := minimum≤first+second

theorem poolingGap (first : Nat) (second : Nat) (minimum : Nat) : small «rabbi-elazar-b-pedat» first second minimum → pool first second minimum → minimum≤first+second ∧ first+second+2≤2*minimum := by
  unfold small pool at *
  grind

theorem boundaryOfAggregation (first : Nat) (second : Nat) (minimum : Nat) : small «rabbi-elazar-b-pedat» first second minimum → pool first second minimum → 0<first ∧ 0<second ∧ 2≤minimum := by
  unfold small pool at *
  grind

end Talmud.SeparateVesselMinimum
