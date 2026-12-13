import VerifiedTalmud.Catalog

/-!
SOURCE: Avodah Zarah 47a:8. Rabbi Yoḥanan distinguishes whether a covering supplied by wind remains in place.
MODEL: Contrast a prior human performance and a natural covering only, testing renewed obligation.
-/
namespace Talmud.WindRecovery
open Catalog

def test (v : Person) (human exposed : Prop) := v=«rabbi-yochanan-b-napacha» ∧ ¬human ∧ exposed

theorem decisive (e : Prop) :
    ¬(test «rabbi-yochanan-b-napacha» True e ↔ test «rabbi-yochanan-b-napacha» False e) ↔ e := by
  simp [test] at * <;> grind

theorem recovery (h : Prop) :
    (test «rabbi-yochanan-b-napacha» h True ∧ ¬test «rabbi-yochanan-b-napacha» h False) ↔ ¬h := by
  simp [test] at * <;> grind

end Talmud.WindRecovery
