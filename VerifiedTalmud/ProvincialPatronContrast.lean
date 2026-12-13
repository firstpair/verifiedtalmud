import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Avodah Zarah 3:1:18. Zeira son of Rabbi Abbahu contrasts limited territorial reach with authority on land and sea.
MODEL: Test coverage of the two named domains. The text has זעירא for the catalog’s זעירה with matching patronymic. Distinguish a single universal authority from combined provincial reach.
-/
namespace Talmud.ProvincialPatronContrast
open Catalog

def test (v : Person) (l s : Prop) := v=«rebbi-zera-b-rebbi-abbahu» ∧ (l ∧ s)

theorem criterion (l s : Prop) :
    (l ∨ s) ∧ ¬test «rebbi-zera-b-rebbi-abbahu» l s ↔ (l ↔ ¬s) := by
  simp [test] at * <;> grind

theorem boundary (l s a b : Prop) (h : ¬test «rebbi-zera-b-rebbi-abbahu» l s) (k : ¬test «rebbi-zera-b-rebbi-abbahu» a b) :
    test «rebbi-zera-b-rebbi-abbahu» (l ∨ a) (s ∨ b) ↔ l ∧ b ∨ a ∧ s := by
  simp [test] at * <;> grind

end Talmud.ProvincialPatronContrast
