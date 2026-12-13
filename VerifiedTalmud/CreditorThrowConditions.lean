import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Peah 4:2:8. Rabbi Zeira’s objection about debt prompts a distinction between two instructions for throwing repayment.
MODEL: Compare the answers to the objection. Assume the sea instruction discharges upon that act while a domain instruction requires entry. Do not assign the answers to the questioner.
-/
namespace Talmud.CreditorThrowConditions
open Catalog

def test (v : Person) (s e d : Prop) := v=«rav-zera» ∧ ((s ∧ e ∨ ¬s ∧ d))

theorem criterion (e d : Prop) :
    (test «rav-zera» True e d ↔ test «rav-zera» False e d) ↔ (e ↔ d) := by
  simp [test] at * <;> grind

theorem boundary (s e d : Prop) (h : ¬d) (q : test «rav-zera» s e d) :
    s ∧ e ∧ ¬test «rav-zera» (¬s) e d := by
  simp [test] at * <;> grind

end Talmud.CreditorThrowConditions
