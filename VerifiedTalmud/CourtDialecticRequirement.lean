import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 17a:22. Rav Yehuda transmits Rav’s necessary dialectical qualification for the Sanhedrin.
MODEL: Model the capacity to make an argument rather than its legal conclusion. Among n candidates let x lack this qualification and s be seats to fill. Assume selection without repetition. Test only the numerical obstacle from this criterion.
-/
namespace Talmud.CourtDialecticRequirement
open Catalog

def test (v w : Person) (n x s : Nat) := v=«rav-yehudah-b-yechezkel» ∧ w=«rav» ∧ (x≤n ∧ s≤n-x)

theorem criterion (n x s : Nat) (q : test «rav-yehudah-b-yechezkel» «rav» n x s) :
    x+s≤n ∧ (s=n → x=0) := by
  simp [test,«rav-yehudah-b-yechezkel»,«rav»] at * <;> grind

theorem boundary (n x s k : Nat) (q : test «rav-yehudah-b-yechezkel» «rav» n x s) :
    test «rav-yehudah-b-yechezkel» «rav» n (x+k) s ↔ k≤n-(x+s) := by
  simp [test,«rav-yehudah-b-yechezkel»,«rav»] at * <;> grind

end Talmud.CourtDialecticRequirement
