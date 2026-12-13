import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Kilayim 8:1:9. Rabbi Yoḥanan reads the addition as plowing and Rabbi Elazar as the preliminary periods. Different textual versions support each.
MODEL: Test support by the two cited formulations only and distinguish evidence from final adjudication.
-/
namespace Talmud.AdditionsTextualSupport
open Catalog

def test (v : Person) (p n : Prop) := v=«rabbi-yochanan-b-napacha» ∧ p ∨ v=«rabbi-elazar-b-pedat» ∧ n

theorem criterion (p n : Prop) :
    (test «rabbi-yochanan-b-napacha» p n ↔ test «rabbi-elazar-b-pedat» p n) ↔ (p ↔ n) := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-elazar-b-pedat»] at * <;> grind

theorem boundary (p n : Prop) (h : p ∨ n) :
    ¬(test «rabbi-yochanan-b-napacha» p n ∧ test «rabbi-elazar-b-pedat» p n) ↔ (p ↔ ¬n) := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-elazar-b-pedat»] at * <;> grind

end Talmud.AdditionsTextualSupport
