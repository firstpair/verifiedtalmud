import VerifiedTalmud.Catalog

/-!
SOURCE: Avodah Zarah 29a:6. Rav Pappa reports having tried the foregoing alternatives without obtaining relief until a later event.
MODEL: Use only the logic of a counterexample to universal success. Separate trying the earlier alternatives from the subsequent observation and draw no medical or causal conclusion.
-/
namespace Talmud.FailedRemedyInference
open Catalog

def test (v : Person) (a e : Prop) := v=«rav-pappa» ∧ (a → e)

theorem criterion (a e : Prop) :
    ¬test «rav-pappa» a e ↔ a ∧ ¬e := by
  simp [test] at * <;> grind

theorem boundary (a e l : Prop) (h : ¬test «rav-pappa» a e) :
    ¬test «rav-pappa» a e ∧ (test «rav-pappa» a (e ∨ l) ↔ l) := by
  simp [test] at * <;> grind

end Talmud.FailedRemedyInference
