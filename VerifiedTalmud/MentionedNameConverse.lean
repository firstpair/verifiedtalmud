import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 63b:9-10. Rabbi Yoḥanan permits mention of names in Scripture. The objection probes the converse and Gad is found in Isaiah.
MODEL: Test the sufficient condition separately from its proposed converse. Written means attested anywhere in the scriptural text as used here.
-/
namespace Talmud.MentionedNameConverse
open Catalog

def test (v : Person) (written permitted : Prop) := v=«rabbi-yochanan-b-napacha» ∧ (written → permitted)

theorem criterion (w p : Prop) :
    (test «rabbi-yochanan-b-napacha» w p ∧ ¬(p → w)) ↔ p ∧ ¬w := by
  simp [test] at * <;> grind

theorem boundary (w p : Prop) (h : test «rabbi-yochanan-b-napacha» w p) :
    test «rabbi-yochanan-b-napacha» True p ↔ w ∨ (p ∧ ¬w) := by
  simp [test] at * <;> grind

end Talmud.MentionedNameConverse
