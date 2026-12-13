import VerifiedTalmud.Catalog

/-!
SOURCE: Megillah 7a:4-6. Rabbi Yehoshua and Rabbi Elazar Hamodai group the Torah mentions differently in the discussion of Esther’s request.
MODEL: Count places among three, one for Prophets and either two or one for Torah. Remaining places are available for the scroll.
-/
namespace Talmud.EstherThreePlaces
open Catalog

def test (v : Person) (t m : Nat) := t+1+m=3 ∧ (v=«rabbi-yehoshua-b-hananyah» ∧ t=2 ∨ v=«rabbi-elazar-hamodai» ∧ t=1)

theorem criterion (t m u v : Nat) (h : test «rabbi-yehoshua-b-hananyah» t m) (q : test «rabbi-elazar-hamodai» u v) :
    u+1=t ∧ m+1=v := by
  simp [test,«rabbi-yehoshua-b-hananyah»,«rabbi-elazar-hamodai»] at * <;> grind

theorem boundary (t m : Nat) :
    (test «rabbi-yehoshua-b-hananyah» t m ∨ test «rabbi-elazar-hamodai» t m) ∧ 0<m ↔ t=1 ∧ m=1 := by
  simp [test,«rabbi-yehoshua-b-hananyah»,«rabbi-elazar-hamodai»] at * <;> grind

end Talmud.EstherThreePlaces
