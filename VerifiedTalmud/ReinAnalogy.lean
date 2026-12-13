import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 9a:14-15. Rabbi Abbahu proposes acquisition by ability to pull. The Gemara rejects the argument via a garment lifted in halves.
MODEL: Compare the rejected full allocation to the first lifter against a symmetric split in half-units.
-/
namespace Talmud.ReinAnalogy
open Catalog

def test (v : Person) (half : Nat) := if v=«rabbi-abahu» then 2*half else half

theorem excess (n : Nat) :
    test «rabbi-abahu» n-n=n ∧ (test «rabbi-abahu» n=n ↔ n=0) := by
  simp [test] at * <;> omega

theorem budget (n second : Nat) :
    test «rabbi-abahu» n+second≤2*n ↔ second=0 := by
  simp [test] at * <;> omega

end Talmud.ReinAnalogy
