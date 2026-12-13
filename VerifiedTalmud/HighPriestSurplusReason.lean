import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 108a:18-20. Rav Nahman bar Yitzhak uses Rabbi Yehuda’s classification of the high priest’s tenth of an ephah to infer the fate of its surplus.
MODEL: Combine the report’s exclusion from sin offerings and requirement of frankincense with the amora’s conditional inference. No converse for other offerings.
-/
namespace Talmud.HighPriestSurplusReason
open Catalog

def test (v w : Person) (s f r : Prop) := v=«rav-nahman-b-yitzhak» ∧ w=«rabbi-yehudah-b-ilai» ∧ (¬s ∧ f ∧ (¬s → r))

theorem criterion (s f : Prop) :
    ¬test «rav-nahman-b-yitzhak» «rabbi-yehudah-b-ilai» s f False := by
  simp [test,«rav-nahman-b-yitzhak»,«rabbi-yehudah-b-ilai»] at * <;> grind

theorem boundary (s r : Prop) :
    (∃ f : Prop, test «rav-nahman-b-yitzhak» «rabbi-yehudah-b-ilai» s f r) ↔ ¬s ∧ r := by
  constructor <;> intro h
  · obtain ⟨f,hf⟩ := h
    simp [test] at hf <;> grind
  · exact ⟨True, by simp [test] <;> grind⟩

end Talmud.HighPriestSurplusReason
