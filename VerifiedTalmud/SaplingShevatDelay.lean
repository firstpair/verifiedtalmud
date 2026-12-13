import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Rosh Hashanah 1:2:4. The thirty-day year credit is followed by the additional fruit restriction to mid-Shevat. Zeira expounds the extension into the next year.
MODEL: Restrict to year-credit cases at the end of the counted years. Use the fifteenth as first day outside the extra interval, ignoring subsequent obligations.
-/
namespace Talmud.SaplingShevatDelay
open Catalog

def test (v : Person) (creditAlone : Prop) (leadDays shevatDay : Nat) := v=«rav-zera» ∧ 30≤leadDays ∧ (creditAlone ∨ 15≤shevatDay)

theorem criterion (l d : Nat) :
    test «rav-zera» True l d ∧ ¬test «rav-zera» False l d ↔ 30≤l ∧ d<15 := by
  simp [test] at * <;> grind

theorem boundary (l d : Nat) :
    test «rav-zera» False l (d+1) ∧ ¬test «rav-zera» False l d ↔ 30≤l ∧ d=14 := by
  simp [test] at * <;> grind

end Talmud.SaplingShevatDelay
