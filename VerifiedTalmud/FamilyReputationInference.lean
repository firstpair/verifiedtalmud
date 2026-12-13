import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 52a:2-3. Rabbi Meir describes an inherited loss of honor. Rav Ashi adduces a label used even for the child of a righteous parent.
MODEL: Distinguish a social attribution from the father’s actual character. Model the label as triggered by actual fault or social transfer.
-/
namespace Talmud.FamilyReputationInference
open Catalog

def test (v : Person) (fault transferred label : Prop) := (v=«rabbi-meir» ∧ transferred → label) ∧ (v=«rav-ashi» → (label ↔ fault ∨ transferred))

theorem criterion (f t l : Prop) (h : test «rav-ashi» f t l) :
    l ∧ ¬f ↔ t ∧ ¬f := by
  simp [test,«rabbi-meir»,«rav-ashi»] at * <;> grind

theorem boundary (f l : Prop) :
    test «rabbi-meir» f True l ∧ test «rav-ashi» f True l ↔ l := by
  simp [test,«rabbi-meir»,«rav-ashi»] at * <;> grind

end Talmud.FamilyReputationInference
