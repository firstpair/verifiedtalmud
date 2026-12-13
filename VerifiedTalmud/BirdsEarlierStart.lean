import VerifiedTalmud.Catalog

/-!
SOURCE: Kiddushin 57a:6-7. Rabbi Yohanan and Reish Lakish date the onset of prohibited benefit from designation and slaughter differently.
MODEL: Use ordered integer times of designation a and slaughter s for the bird slaughtered in a valid rite. Restrict to onset without extrapolating to the released bird.
-/
namespace Talmud.BirdsEarlierStart
open Catalog

def test (v : Person) (a s t : Nat) := a≤s ∧ (v=«rabbi-yochanan-b-napacha» ∧ s≤t ∨ v=«rabbi-shimon-b-lakish» ∧ a≤t)

theorem criterion (a s t : Nat) :
    test «rabbi-shimon-b-lakish» a s t ∧ ¬test «rabbi-yochanan-b-napacha» a s t ↔ a≤t ∧ t<s := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at * <;> grind

theorem boundary (a s t d : Nat) (q : test «rabbi-shimon-b-lakish» a s t) (h : ¬test «rabbi-yochanan-b-napacha» a s t) :
    test «rabbi-yochanan-b-napacha» a s (t+d) ↔ s-t≤d := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at * <;> grind

end Talmud.BirdsEarlierStart
