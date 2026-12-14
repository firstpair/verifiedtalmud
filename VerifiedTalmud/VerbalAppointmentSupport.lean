import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yoma 1:1:26. Rabbi Zeira infers oral ordination from a priestly precedent, followed by a separate citation.
MODEL: Compare support by analogy with the independent conditional offer. Treat the latter as evidence for the form of appointment without claiming its condition was fulfilled.
-/
namespace Talmud.VerbalAppointmentSupport
open Catalog

def test (v : Person) (p a c : Prop) := v=«rav-zera» ∧ (p ∧ a ∨ c)

theorem criterion (p a c : Prop) :
    test «rav-zera» p a c ∧ ¬test «rav-zera» p False c ↔ p ∧ a ∧ ¬c := by
  simp [test] at * <;> grind

theorem boundary (p a c : Prop) :
    test «rav-zera» False a c ∧ test «rav-zera» p False c ↔ c := by
  simp [test] at * <;> grind

end Talmud.VerbalAppointmentSupport
