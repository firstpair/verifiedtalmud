import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 7a:1-2. Rabbi Joshua ben Korha treats offering a choice as a mitzvah while Rabbi Shimon ben Menasya restricts compromise after the direction is known.
MODEL: Record the initial duty to offer a choice and the later bar to proposing compromise separately. Do not infer any duty to accept.
-/
namespace Talmud.CompromiseBeforeDecision
open Catalog

def test (v : Person) (h k a : Prop) := (v=«rabbi-yehoshua-b-korha» ∧ (¬h → a)) ∨ (v=«rabbi-shimon-b-menasya» ∧ (h ∧ k → ¬a))

theorem criterion (h k : Prop) :
    test «rabbi-yehoshua-b-korha» h k True ∧ ¬test «rabbi-shimon-b-menasya» h k True ↔ h ∧ k := by
  simp [test,«rabbi-yehoshua-b-korha»,«rabbi-shimon-b-menasya»] at * <;> grind

theorem boundary (h k : Prop) :
    (test «rabbi-yehoshua-b-korha» h k False ∧ test «rabbi-shimon-b-menasya» h k True) ↔ h ∧ ¬k := by
  simp [test,«rabbi-yehoshua-b-korha»,«rabbi-shimon-b-menasya»] at * <;> grind

end Talmud.CompromiseBeforeDecision
