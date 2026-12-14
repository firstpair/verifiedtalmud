import VerifiedTalmud.Catalog

/-!
SOURCE: Yoma 75b:3. Rabbi Yehoshua ben Korha’s rereading about food accompanying manna meets Rabbi’s appeal to an explicit verse.
MODEL: Treat the alternative scriptural witnesses as sufficient sources for the proposed food inference, without extending the derashah to a general dietary principle.
-/
namespace Talmud.QuailProofRedundancy
open Catalog

def test (v w : Person) (a p q : Prop) := v=«rabbi-yehoshua-b-korha» ∧ w=«rabi» ∧ ((a → q) ∧ (p → q))

theorem criterion (a p q : Prop) (h : test «rabbi-yehoshua-b-korha» «rabi» a p q) (k : p) :
    q ∧ test «rabbi-yehoshua-b-korha» «rabi» (¬a) p q := by
  simp [test,«rabbi-yehoshua-b-korha»,«rabi»] at * <;> grind

theorem boundary (a p : Prop) :
    test «rabbi-yehoshua-b-korha» «rabi» a p False ↔ ¬a ∧ ¬p := by
  simp [test,«rabbi-yehoshua-b-korha»,«rabi»] at * <;> grind

end Talmud.QuailProofRedundancy
