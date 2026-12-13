import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shabbat 19:1:7. Rabbi Yose son of Rabbi Abun reports Rav Huna’s inference from open transport to a restriction on forming a human wall.
MODEL: Formalize the implicit premise that if a lawful and available alternative must be used, the open route would not be prescribed. This isolates the dependence on availability.
-/
namespace Talmud.HumanPartitionInference
open Catalog

def test (v w : Person) (p a o : Prop) := v=«rebbi-yose-b-rebbu-abun» ∧ w=«rav-huna» ∧ (p ∧ a → ¬o)

theorem criterion (p a : Prop) :
    test «rebbi-yose-b-rebbu-abun» «rav-huna» p a True ↔ ¬p ∨ ¬a := by
  simp [test,«rebbi-yose-b-rebbu-abun»,«rav-huna»] at * <;> grind

theorem boundary (a o : Prop) :
    test «rebbi-yose-b-rebbu-abun» «rav-huna» False a o ∧ ¬test «rebbi-yose-b-rebbu-abun» «rav-huna» True a o ↔ a ∧ o := by
  simp [test,«rebbi-yose-b-rebbu-abun»,«rav-huna»] at * <;> grind

end Talmud.HumanPartitionInference
