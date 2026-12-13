import VerifiedTalmud.Catalog

/-!
SOURCE: Sotah 15a:5-6. Reish Lakish extends the leavening prohibition to the portion assigned to priests despite their permitted additions.
MODEL: For the priests’ share compare additions of wine, oil and honey by whether each contributes to prohibited leavening. Assume no other causes and treat any one cause as sufficient. No claim is made about which additions actually leaven.
-/
namespace Talmud.PriestlyPortionLeaven
open Catalog

def test (v : Person) (a b c : Prop) := v=«rabbi-shimon-b-lakish» ∧ (¬(a ∨ b ∨ c))

theorem criterion (a b c : Prop) :
    test «rabbi-shimon-b-lakish» a b c ↔ test «rabbi-shimon-b-lakish» a b False ∧ test «rabbi-shimon-b-lakish» False b c := by
  simp [test] at * <;> grind

theorem boundary (a b c : Prop) (q : ¬test «rabbi-shimon-b-lakish» a b c) :
    test «rabbi-shimon-b-lakish» a False c ↔ b ∧ ¬a ∧ ¬c := by
  simp [test] at * <;> grind

end Talmud.PriestlyPortionLeaven
