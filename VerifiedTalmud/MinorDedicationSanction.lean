import VerifiedTalmud.Catalog

/-!
SOURCE: Niddah 46b:8-9. Rabbi Yohanan and Reish Lakish affirm liability for eligible consumers and the Gemara links it to the near-adult minor’s status.
MODEL: Test Rav Yirmeya’s challenge. Assume a common authority level for dedication and vow. In these cases only a Torah-level act gives the sanction, and annulment of a Torah-level vow requires authority at that level. The model tests the objection, leaving further answers open.
-/
namespace Talmud.MinorDedicationSanction
open Catalog

def test (v w : Person) (t l m a : Prop) := v=«rabbi-yochanan-b-napacha» ∧ w=«rabbi-shimon-b-lakish» ∧ ((l ↔ t) ∧ (a → t → m))

theorem criterion (t l m a : Prop) (q : test «rabbi-yochanan-b-napacha» «rabbi-shimon-b-lakish» t l m a) (h : l) (p : a) :
    t ∧ m ∧ ¬test «rabbi-yochanan-b-napacha» «rabbi-shimon-b-lakish» t l False a := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at * <;> grind

theorem boundary (t l : Prop) :
    test «rabbi-yochanan-b-napacha» «rabbi-shimon-b-lakish» t l False True ↔ ¬t ∧ ¬l := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at * <;> grind

end Talmud.MinorDedicationSanction
