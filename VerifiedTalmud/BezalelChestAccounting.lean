import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shekalim 6:1:13. Reish Lakish describes Bezalel making one overlaid chest, in contrast to the nested account.
MODEL: Both require gold inside and outside. Compare the supplemental reading covering the upper rim in the nested account with the seams in Rabbi Pinhas’s gloss on the single chest. A true selector chooses the latter. This tests the textual requirements, not alternative historical reconstructions.
-/
namespace Talmud.BezalelChestAccounting
open Catalog

def test (v w : Person) (i o r s c : Prop) := v=«betzalel» ∧ w=«rabbi-shimon-b-lakish» ∧ (i ∧ o ∧ ((c ∧ s) ∨ (¬c ∧ r)))

theorem criterion (i o r s : Prop) :
    test «betzalel» «rabbi-shimon-b-lakish» i o r s True ∧ test «betzalel» «rabbi-shimon-b-lakish» i o r s False ↔ i ∧ o ∧ r ∧ s := by
  simp [test,«betzalel»,«rabbi-shimon-b-lakish»] at * <;> grind

theorem boundary (i o r s : Prop) (h : i ∧ o) :
    ((test «betzalel» «rabbi-shimon-b-lakish» i o r s True ↔ test «betzalel» «rabbi-shimon-b-lakish» i o r s False) ↔ (r ↔ s)) := by
  simp [test,«betzalel»,«rabbi-shimon-b-lakish»] at * <;> grind

end Talmud.BezalelChestAccounting
