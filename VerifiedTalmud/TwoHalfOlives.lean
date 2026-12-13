import VerifiedTalmud.Catalog

namespace Talmud.TwoHalfOlives
open Catalog

/- SOURCE: Jerusalem Talmud Pesachim 5:4:8.
MODELING: Zeira’s contrast between one vessel and one house. Count in half-olive units. Do not settle the later application. -/

def vessel (p : Person) (first : Nat) (second : Nat) := p=«rav-zera» ∧ 2≤first+second

def house (first : Nat) (second : Nat) := 2≤first ∨ 2≤second

theorem uniqueSplit (first : Nat) (second : Nat) : vessel «rav-zera» first second ∧ ¬house first second ↔ first=1 ∧ second=1 := by
  unfold vessel house at *
  grind

theorem noReverse (first : Nat) (second : Nat) : house first second → vessel «rav-zera» first second := by
  unfold vessel house at *
  grind

end Talmud.TwoHalfOlives
