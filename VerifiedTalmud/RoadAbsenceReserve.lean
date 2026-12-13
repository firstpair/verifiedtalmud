import VerifiedTalmud.Catalog

/-!
SOURCE: Kiddushin 81a:2. Rav Yehuda reports Rav’s distinction between the city and the road in the qualified company case.
MODEL: Count eligible companions only. Model possible temporary absence by a reserve of one on the road and none in town. The witness explanation for a separate escort is independent.
-/
namespace Talmud.RoadAbsenceReserve
open Catalog

def test (v w : Person) (r : Prop) (n : Nat) := v=«rav-yehudah-b-yechezkel» ∧ w=«rav» ∧ ((r → 3≤n) ∧ (¬r → 2≤n))

theorem criterion (n : Nat) :
    test «rav-yehudah-b-yechezkel» «rav» True n ↔ test «rav-yehudah-b-yechezkel» «rav» False n ∧ test «rav-yehudah-b-yechezkel» «rav» False (n-1) := by
  simp [test,«rav-yehudah-b-yechezkel»,«rav»] at * <;> omega

theorem boundary (n m : Nat) (q : test «rav-yehudah-b-yechezkel» «rav» False n) :
    test «rav-yehudah-b-yechezkel» «rav» True (n+m) ↔ 2<n ∨ 0<m := by
  simp [test,«rav-yehudah-b-yechezkel»,«rav»] at * <;> omega

end Talmud.RoadAbsenceReserve
