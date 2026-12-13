import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 141a:5-7. Rava reads repeated release from the first word, rejecting a two-release ceiling.
MODEL: Assume a continuing duty after each return with the young still unclaimed. Treat a hundred as emphatic, not an upper limit.
-/
namespace Talmud.RepeatedRelease
open Catalog

def test (v : Person) (returns : Nat) := if v=«rava» then returns+1 else 0

theorem excess (r : Nat) :
    test «rava» r-min 2 (r+1)=r-1 := by
  simp [test] at * <;> omega

theorem compose (r s : Nat) :
    test «rava» (r+s)=test «rava» r+test «rava» s-1 := by
  simp [test] at * <;> omega

end Talmud.RepeatedRelease
