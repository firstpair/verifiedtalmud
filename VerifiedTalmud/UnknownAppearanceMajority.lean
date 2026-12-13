import VerifiedTalmud.Catalog

/-!
SOURCE: Niddah 21a:10-11. Rabbi Yohanan explains Rabbi Yehuda’s recourse to majority when appearance is unknown.
MODEL: Compare known qualifying status and a majority fallback, treating the majority as a legal premise only.
-/
namespace Talmud.UnknownAppearanceMajority
open Catalog

def test (v w : Person) (k q m : Prop) := v=«rabbi-yochanan-b-napacha» ∧ w=«rabbi-yehudah-b-ilai» ∧ ((k ∧ q) ∨ (¬k ∧ m))

theorem criterion (k q : Prop) :
    test «rabbi-yochanan-b-napacha» «rabbi-yehudah-b-ilai» k q True ∧ ¬test «rabbi-yochanan-b-napacha» «rabbi-yehudah-b-ilai» k q False ↔ ¬k := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-yehudah-b-ilai»] at * <;> grind

theorem boundary (q m : Prop) :
    (test «rabbi-yochanan-b-napacha» «rabbi-yehudah-b-ilai» True q m ↔ test «rabbi-yochanan-b-napacha» «rabbi-yehudah-b-ilai» False q m) ↔ (q ↔ m) := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-yehudah-b-ilai»] at * <;> grind

end Talmud.UnknownAppearanceMajority
