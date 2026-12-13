import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bikkurim 2:1:15. Rabbi Zeira’s transmitted reading restricts a prohibition to eating tithe, prompting a proposed distinction between eating and contact.
MODEL: Isolate the intermediate reconciliation before its objection. Let e record intended eating, t contact and r a washing requirement. Eating is assumed to involve contact. Compare with the hypothesis that contact alone suffices.
-/
namespace Talmud.TitheContactScope
open Catalog

def test (v : Person) (e t r : Prop) := v=«rav-zera» ∧ ((e → t) ∧ (e ↔ r))

theorem criterion (e t r : Prop) (q : test «rav-zera» e t r) :
    ((t → r) ↔ (t ↔ e)) := by
  simp [test] at * <;> grind

theorem boundary (e t : Prop) :
    test «rav-zera» e t False ∧ t ↔ ¬e ∧ t := by
  simp [test] at * <;> grind

end Talmud.TitheContactScope
