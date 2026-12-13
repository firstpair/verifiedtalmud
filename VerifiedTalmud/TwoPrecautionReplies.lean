import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 123b:2-3. Rav Yosef separately invokes the visible tear and priestly diligence.
MODEL: Represent independent concerns about misunderstanding and inadequate performance. Each answer discharges its own objection, leaving other grounds open.
-/
namespace Talmud.TwoPrecautionReplies
open Catalog

def test (v : Person) (m t i p : Prop) := v=«rav-yosef-b-chiyya» ∧ ((m → t) ∧ (i → p))

theorem criterion (m t i p : Prop) (q : test «rav-yosef-b-chiyya» m t i p) :
    test «rav-yosef-b-chiyya» m False i p ↔ ¬m := by
  simp [test] at * <;> grind

theorem boundary (m i : Prop) :
    test «rav-yosef-b-chiyya» m True i False ∧ ¬test «rav-yosef-b-chiyya» m False i True ↔ m ∧ ¬i := by
  simp [test] at * <;> grind

end Talmud.TwoPrecautionReplies
