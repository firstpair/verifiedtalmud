import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 7a:4. Rabbah replaces the attributed half-sum ceiling measure with ordinary habitability.
MODEL: Represent ordinary clearance by a fixed benchmark independent of footprint. Compare sufficiency, not a numerical value attributed to Rabbah, and retain the half-sum only as the rejected report.
-/
namespace Talmud.CeilingReportCorrection
open Catalog

def test (v : Person) (b : Prop) (x y h t : Nat) := v=«rabbah-b-nachmani» ∧ ((b ∧ t≤h ∨ ¬b ∧ x+y≤2*h))

theorem criterion (x y h t : Nat) :
    test «rabbah-b-nachmani» True x y h t ∧ ¬test «rabbah-b-nachmani» False x y h t ↔ t≤h ∧ 2*h<x+y := by
  simp [test] at * <;> omega

theorem boundary (x y h t : Nat) (q : test «rabbah-b-nachmani» False x y h t) :
    test «rabbah-b-nachmani» False (x+2) y (h+1) t ∧ (test «rabbah-b-nachmani» True x y h t ↔ test «rabbah-b-nachmani» True (x+2) y h t) := by
  simp [test] at * <;> omega

end Talmud.CeilingReportCorrection
