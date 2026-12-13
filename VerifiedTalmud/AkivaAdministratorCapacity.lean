import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Peah 4:6:7-8. Rabbi Akiva’s acquisition for the poor is explained by earlier poverty or later administrative capacity. Rabbi Yehoshua ben Levi recognizes personal eligibility.
MODEL: Compare the suggested grounds only and do not read failure of a ground as a final decision.
-/
namespace Talmud.AkivaAdministratorCapacity
open Catalog

def test (v : Person) (p a : Prop) := v=«rabbi-akiva» ∧ (p ∨ a) ∨ v=«rabbi-yehoshua-b-levi» ∧ p

theorem criterion (p a : Prop) :
    test «rabbi-akiva» p a ∧ ¬test «rabbi-yehoshua-b-levi» p a ↔ a ∧ ¬p := by
  simp [test,«rabbi-akiva»,«rabbi-yehoshua-b-levi»] at * <;> grind

theorem boundary (p a : Prop) (h : test «rabbi-akiva» p a) :
    (¬a → test «rabbi-yehoshua-b-levi» p a) ∧ (¬test «rabbi-yehoshua-b-levi» p a → a) := by
  simp [test,«rabbi-akiva»,«rabbi-yehoshua-b-levi»] at * <;> grind

end Talmud.AkivaAdministratorCapacity
