import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Taanit 3:6:3. An incident in Josiah’s time supports extending the alarm beyond declared warfare.
MODEL: Use the precedent for peacetime passage as an additional sufficient ground alongside open war. Leave the other alarms independent and trace only the contribution of this extension.
-/
namespace Talmud.JosiahPeaceException
open Catalog

def test (v : Person) (p w o : Prop) := v=«josiah» ∧ (p ∨ w ∨ o)

theorem criterion (p w o : Prop) :
    (test «josiah» p w o ∧ ¬test «josiah» False w o) ↔ p ∧ ¬w ∧ ¬o := by
  simp [test] at * <;> grind

theorem boundary (p w o : Prop) (h : test «josiah» p w o) :
    (¬test «josiah» p False o ↔ w ∧ ¬p ∧ ¬o) ∧ (¬test «josiah» p w False → o ∧ ¬w) := by
  simp [test] at * <;> grind

end Talmud.JosiahPeaceException
