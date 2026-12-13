import VerifiedTalmud.Catalog

/-!
SOURCE: Shevuot 33b:1-4. Rabbi Elazar son of Rabbi Shimon allows testimony after admission. The final clause is limited to admission without witnesses.
MODEL: Use a flag for an independent sufficient witness group and model only the exemption from the fine by admission.
-/
namespace Talmud.AdmissionAlone
open Catalog

def test (v : Person) (admission witnesses : Prop) := v=«rabbi-elazar-b-shimon» ∧ admission ∧ ¬witnesses

theorem additional (a w x : Prop) :
    (test «rabbi-elazar-b-shimon» a w ∧ ¬test «rabbi-elazar-b-shimon» a (w ∨ x)) ↔ a ∧ ¬w ∧ x := by
  simp [test] at * <;> grind

theorem nonexclusive (a w : Prop) (h : ¬test «rabbi-elazar-b-shimon» a w) (k : a) :
    w ∧ ¬test «rabbi-elazar-b-shimon» (¬a) w := by
  simp [test] at * <;> grind

end Talmud.AdmissionAlone
