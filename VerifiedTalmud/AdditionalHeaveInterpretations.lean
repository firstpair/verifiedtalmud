import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Terumot 4:3:7. Reish Lakish asks Rabbi Yoḥanan about added heave. The passage tests whether an isolated opinion can favor exemption given a proposed a fortiori argument.
MODEL: Use the local comparison between Rabbi Yehuda and the Sages. Model isolation by different outcomes, retaining the proposed implication.
-/
namespace Talmud.AdditionalHeaveInterpretations
open Catalog

def test (v : Person) (respondent : Person) (yehudaExempt sagesExempt : Prop) := v=«rabbi-shimon-b-lakish» ∧ respondent=«rabbi-yochanan-b-napacha» ∧ (yehudaExempt → sagesExempt) ∧ ¬(yehudaExempt ↔ sagesExempt)

theorem criterion (y s : Prop) :
    test «rabbi-shimon-b-lakish» «rabbi-yochanan-b-napacha» y s ↔ ¬y ∧ s := by
  simp [test,«rabbi-shimon-b-lakish»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (y s : Prop) :
    ¬test «rabbi-shimon-b-lakish» «rabbi-yochanan-b-napacha» y s ∧ ¬(y ↔ s) ↔ y ∧ ¬s := by
  simp [test,«rabbi-shimon-b-lakish»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.AdditionalHeaveInterpretations
