import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 83a:13-14. Rabbi Elazar reports Rabbi Yohanan’s restoration of the money rule on the four occasions.
MODEL: For otherwise effective transactions, model acquisition by pulling in general and by payment alone on the specified occasions. Compare the same buyer on an ordinary day and a special day.
-/
namespace Talmud.FestivalMoneyAcquisition
open Catalog

def test (v w : Person) (f m p : Prop) := v=«rabbi-elazar-b-pedat» ∧ w=«rabbi-yochanan-b-napacha» ∧ (p ∨ f ∧ m)

theorem criterion (m p : Prop) :
    test «rabbi-elazar-b-pedat» «rabbi-yochanan-b-napacha» True m p ∧ ¬test «rabbi-elazar-b-pedat» «rabbi-yochanan-b-napacha» False m p ↔ m ∧ ¬p := by
  simp [test,«rabbi-elazar-b-pedat»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (f m : Prop) :
    test «rabbi-elazar-b-pedat» «rabbi-yochanan-b-napacha» f m True ∧ ¬test «rabbi-elazar-b-pedat» «rabbi-yochanan-b-napacha» f m False ↔ ¬f ∨ ¬m := by
  simp [test,«rabbi-elazar-b-pedat»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.FestivalMoneyAcquisition
