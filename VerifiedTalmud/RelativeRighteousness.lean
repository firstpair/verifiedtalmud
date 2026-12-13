import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 7b:21. Huna contrasts a person more righteous than another with one wholly righteous in explaining the apparent contradiction.
MODEL: Use a bounded ordinal scale for the contrast, with the maximal rank representing completeness. No real moral scores assigned.
-/
namespace Talmud.RelativeRighteousness
open Catalog

def test (v : Person) (other person topRank : Nat) := v=«rav-huna» ∧ other<person ∧ person<topRank

theorem criterion (o t : Nat) :
    (∃ p, test «rav-huna» o p t) ↔ o+2≤t := by
  constructor
  · rintro ⟨p,_,h,k⟩
    omega
  · intro h
    exact ⟨o+1,rfl,by omega⟩

theorem boundary (o p t : Nat) (_h : test «rav-huna» o p t) :
    ¬test «rav-huna» o (p+1) t ↔ t=p+1 := by
  simp [test] at * <;> grind

end Talmud.RelativeRighteousness
