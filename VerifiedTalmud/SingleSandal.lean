import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 61a:1-2. Rav Huna favors covering the wounded foot. Ḥiyya bar Rav favors the unwounded foot.
MODEL: Assume precisely one wounded foot. True denotes the left side for either flag.
-/
namespace Talmud.SingleSandal
open Catalog

def test (v : Person) (wound sandal : Prop) := if v=«rav-huna» then (wound ↔ sandal) else ¬(wound ↔ sandal)

theorem opposite (w s : Prop) :
    test «rav-huna» w s ↔ ¬test «rav-hiyya-b-rav» w s := by
  simp [test,«rav-huna»,«rav-hiyya-b-rav»] at * <;> grind

theorem inverse (w x s : Prop) (h : test «rav-huna» w s) (k : test «rav-hiyya-b-rav» x s) :
    ¬(w ↔ x) := by
  simp [test,«rav-huna»,«rav-hiyya-b-rav»] at * <;> grind

end Talmud.SingleSandal
