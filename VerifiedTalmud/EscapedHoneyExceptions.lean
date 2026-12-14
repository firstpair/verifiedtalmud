import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 80b:5-6. Rav Zevid and Rav Aha bar Yaakov account for honey escaping the hive through different disqualifying surfaces.
MODEL: Consider whether the specified explanation is available rather than inferring either sage rejects the other. Include a hypothesis requiring fitness for food or liquid.
-/
namespace Talmud.EscapedHoneyExceptions
open Catalog

def test (v : Person) (d s f : Prop) := ¬f ∧ ((v=«rav-zevid» ∧ d) ∨ (v=«rav-aha-b-yaakov» ∧ s))

theorem criterion (d s f : Prop) :
    (test «rav-zevid» d s f ∨ test «rav-aha-b-yaakov» d s f) ∧ ¬(test «rav-zevid» d s f ∧ test «rav-aha-b-yaakov» d s f) ↔ ¬f ∧ (d ↔ ¬s) := by
  simp [test,«rav-zevid»,«rav-aha-b-yaakov»] at * <;> grind

theorem boundary (d s f : Prop) :
    (test «rav-zevid» d s f ↔ test «rav-aha-b-yaakov» d s f) ↔ f ∨ (d ↔ s) := by
  simp [test,«rav-zevid»,«rav-aha-b-yaakov»] at * <;> grind

end Talmud.EscapedHoneyExceptions
