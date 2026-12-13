import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 55b:3-5. The Gemara links the exhaustive four to Shimon ben Elazar by contrasting a view that would add Moses and Aaron.
MODEL: Assume four distinct listed cases and two distinct additional candidates. Count only this six-person domain.
-/
namespace Talmud.FourExceptionCount
open Catalog

def test (v : Person) (mosesAdded aaronAdded : Nat) := v=«rabbi-shimon-b-elazar» ∧ 4+mosesAdded+aaronAdded=4

theorem criterion (m a : Nat) :
    test «rabbi-shimon-b-elazar» m a ↔ m=0 ∧ a=0 := by
  simp [test] at * <;> grind

theorem boundary (m a : Nat) (_h : test «rabbi-shimon-b-elazar» m a) :
    4+1+1=(4+m+a)+2 := by
  simp [test] at * <;> grind

end Talmud.FourExceptionCount
