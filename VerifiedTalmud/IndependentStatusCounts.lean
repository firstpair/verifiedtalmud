import VerifiedTalmud.Catalog

/-!
SOURCE: Makkot 13a:9. The Mishnah counts two distinct grounds in the widow and divorcee pair but only one in the divorcee and halutza pair.
MODEL: Model totals for a series of independent instances split between these two patterns only.
-/
namespace Talmud.IndependentStatusCounts
open Catalog

def test (d s t : Nat) := t=2*d+s

theorem criterion (d s t : Nat) (q : test d s t) :
    d+s≤t ∧ t≤2*(d+s) ∧ t-(d+s)=d := by
  simp [test] at * <;> grind

theorem boundary (d s x y t : Nat) (q : test d s t) (h : test x y t) (k : d+s=x+y) :
    d=x ∧ s=y := by
  simp [test] at * <;> grind

end Talmud.IndependentStatusCounts
