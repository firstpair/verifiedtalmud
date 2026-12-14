import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Rosh Hashanah 3:1:10. Rabbi Abba reports Rav Yehuda’s alternative routes through witness or judicial signatures.
MODEL: Treat full authentication for either group as sufficient. Compare the broader first-person proposal through one of either type without attributing that proposal to Rav Yehuda.
-/
namespace Talmud.CourtAuthenticationAlternatives
open Catalog

def test (v w : Person) (a b x y : Prop) := v=«rabbi-abba» ∧ w=«rav-yehudah-b-yechezkel» ∧ ((a → x) ∧ (b → y) ∧ (a ∨ b))

theorem criterion (a b x y : Prop) (h : test «rabbi-abba» «rav-yehudah-b-yechezkel» a b x y) :
    x ∨ y := by
  simp [test,«rabbi-abba»,«rav-yehudah-b-yechezkel»] at * <;> grind

theorem boundary (a b x y : Prop) (h : test «rabbi-abba» «rav-yehudah-b-yechezkel» a b x y) (q : ¬x) :
    b ∧ y ∧ ¬test «rabbi-abba» «rav-yehudah-b-yechezkel» a False x y := by
  simp [test,«rabbi-abba»,«rav-yehudah-b-yechezkel»] at * <;> grind

end Talmud.CourtAuthenticationAlternatives
