import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 59b:8-9. Rav infers Rabbi Hanina’s succession from Levi’s arrival, and the objection tests the alternative death.
MODEL: Assume the two proposed scenarios exhaust the alternatives. In the rival account Levi would stay if he deferred to Rabbi Afes. Treat the prediction of Hanina’s tenure as a separate premise excluding his prior death. The last flag records Levi’s departure.
-/
namespace Talmud.LeviDepartureAlternatives
open Catalog

def test (v w : Person) (h d s u : Prop) := v=«rav» ∧ w=«rabbi-chanina-b-chama» ∧ ((¬h → (d → ¬u) ∧ ¬s) ∧ (h → u))

theorem criterion (d s : Prop) :
    test «rav» «rabbi-chanina-b-chama» True d s True ∧ test «rav» «rabbi-chanina-b-chama» False d s True ↔ ¬d ∧ ¬s := by
  simp [test,«rav»,«rabbi-chanina-b-chama»] at * <;> grind

theorem boundary (h d s u : Prop) (q : test «rav» «rabbi-chanina-b-chama» h d s u) (r : d ∨ s) (k : u) :
    h ∧ ¬test «rav» «rabbi-chanina-b-chama» False d s u := by
  simp [test,«rav»,«rabbi-chanina-b-chama»] at * <;> grind

end Talmud.LeviDepartureAlternatives
