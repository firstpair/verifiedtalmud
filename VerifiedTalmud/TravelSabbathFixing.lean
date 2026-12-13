import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Maasrot 2:2:2-3. Rabbi Yohanan and Resh Lakish differ over the Sabbath fixing fruit for tithes but agree on an overnight stay alone.
MODEL: Hold the fruit not gathered for the Sabbath. Let s be actual Sabbath onset, l an overnight stop and f fixation by these factors. Distinguish a traveler’s planned stop from actual onset.
-/
namespace Talmud.TravelSabbathFixing
open Catalog

def test (v : Person) (s l f : Prop) := (v=«rabbi-yochanan-b-napacha» ∧ (s ↔ f) ∧ (l ∧ ¬s → ¬f)) ∨ (v=«rabbi-shimon-b-lakish» ∧ ¬f)

theorem criterion (s l f : Prop) :
    test «rabbi-yochanan-b-napacha» s l f ∧ test «rabbi-shimon-b-lakish» s l f ↔ ¬s ∧ ¬f := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at * <;> grind

theorem boundary (s l f : Prop) (q : test «rabbi-yochanan-b-napacha» s l f) :
    test «rabbi-yochanan-b-napacha» s (¬l) f ∧ (¬test «rabbi-shimon-b-lakish» s l f ↔ s) := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at * <;> grind

end Talmud.TravelSabbathFixing
