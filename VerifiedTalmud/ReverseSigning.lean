import VerifiedTalmud.Catalog

namespace Talmud.ReverseSigning
open Catalog

/- SOURCE: Bava Batra 161a:3–4.
MODELING: Represent Hisda’s bottom-up alignment by a constant row sum for opposing indices. This models orientation, without claiming a complete solution to later documentary objections. -/

def reverseSigning (p : Person) (total : Nat) (written : Nat) (outer : Nat) := p=«rav-chisda» ∧ (written+outer=total)

theorem criterion (total : Nat) (written : Nat) (outer : Nat) (h : reverseSigning «rav-chisda» total written outer) (x y : Nat) (k : reverseSigning «rav-chisda» total x y) : written<x ↔ y<outer := by
  unfold reverseSigning at *
  grind

theorem consequence (total : Nat) (written : Nat) (outer : Nat) (h : reverseSigning «rav-chisda» total written outer) (x : Nat) (k : reverseSigning «rav-chisda» total x outer) : written=x := by
  unfold reverseSigning at *
  grind

end Talmud.ReverseSigning
