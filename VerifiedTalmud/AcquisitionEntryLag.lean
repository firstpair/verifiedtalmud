import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Kiddushin 1:8:3. The contrast of Joshua’s and Ezra’s entries separates the fourteen-year delay from immediate obligation on acquisition.
MODEL: Use whole years since each entry. Assume a holding acquired at a by elapsed time t. In the first comparison require seven plus seven elapsed, in the second only acquisition.
-/
namespace Talmud.AcquisitionEntryLag
open Catalog

def test (v : Person) (a t : Nat) := a≤t ∧ (v=«joshua» ∧ 7+7≤t ∨ v=«ezra»)

theorem criterion (a t : Nat) :
    test «ezra» a t ∧ ¬test «joshua» a t ↔ a≤t ∧ t<14 := by
  simp [test,«joshua»,«ezra»] at * <;> grind

theorem boundary (a t d : Nat) (q : test «ezra» a t) :
    test «joshua» a (t+d) ↔ 14-t≤d := by
  simp [test,«joshua»,«ezra»] at * <;> grind

end Talmud.AcquisitionEntryLag
