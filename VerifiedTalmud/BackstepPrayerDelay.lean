import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 27a:15. Rav refrains from crossing before Rabbi Yirmeya bar Abba who is still praying.
MODEL: Use ordered completion instants for the two prayers. Model a possible later movement in front of the second person, leaving the separate question of student position open.
-/
namespace Talmud.BackstepPrayerDelay
open Catalog

def test (v w : Person) (a b t : Nat) := v=«rav» ∧ w=«rav-yirmeyah-b-abba» ∧ (a<b ∧ b≤a+t)

theorem criterion (a b t : Nat) (h : a<b) :
    test «rav» «rav-yirmeyah-b-abba» a b t ↔ b-a≤t := by
  simp [test,«rav»,«rav-yirmeyah-b-abba»] at * <;> grind

theorem boundary (a b t u : Nat) (h : test «rav» «rav-yirmeyah-b-abba» a b t) :
    test «rav» «rav-yirmeyah-b-abba» a (b+u) t ↔ u≤a+t-b := by
  simp [test,«rav»,«rav-yirmeyah-b-abba»] at * <;> grind

end Talmud.BackstepPrayerDelay
