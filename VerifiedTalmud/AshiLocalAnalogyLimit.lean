import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 48b:9. Rav Ashi rejects extending Rav Nahman’s protection case by mere analogy across different defects.
MODEL: Let s denote protection in the cited case and t protection in the target. Formalize the challenged transfer as an additional premise u and leave the target open without that premise.
-/
namespace Talmud.AshiLocalAnalogyLimit
open Catalog

def test (v w : Person) (u s t : Prop) := v=«rav-ashi» ∧ w=«rav-nachman-b-yaakov» ∧ (s ∧ (u → s → t))

theorem criterion (s t : Prop) :
    test «rav-ashi» «rav-nachman-b-yaakov» False s t ∧ ¬test «rav-ashi» «rav-nachman-b-yaakov» True s t ↔ s ∧ ¬t := by
  simp [test,«rav-ashi»,«rav-nachman-b-yaakov»] at * <;> grind

theorem boundary (u s : Prop) :
    test «rav-ashi» «rav-nachman-b-yaakov» u s True ∧ test «rav-ashi» «rav-nachman-b-yaakov» u s False ↔ s ∧ ¬u := by
  simp [test,«rav-ashi»,«rav-nachman-b-yaakov»] at * <;> grind

end Talmud.AshiLocalAnalogyLimit
