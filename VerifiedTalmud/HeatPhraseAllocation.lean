import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Berakhot 4:1:10. Rabbi Yehuda’s morning limit is derived through Rabbi Yishmael’s contrast of heat of the sun and heat of the day.
MODEL: Allow only four and six, assign distinct times to the two phrases and transfer the sun time to morning.
-/
namespace Talmud.HeatPhraseAllocation
open Catalog

def test (v : Person) (s d m : Nat) := (v=«rabbi-yehudah-b-ilai» ∧ m=s ∨ v=«rabbi-yishmael-b-elisha» ∧ (s=4 ∨ s=6) ∧ d=6 ∧ s≠d)

theorem criterion (s d m : Nat) (h : test «rabbi-yishmael-b-elisha» s d m) :
    test «rabbi-yehudah-b-ilai» s d m ↔ m+2=d := by
  simp [test,«rabbi-yehudah-b-ilai»,«rabbi-yishmael-b-elisha»] at * <;> grind

theorem boundary (s d m : Nat) (h : test «rabbi-yehudah-b-ilai» s d m) (q : test «rabbi-yishmael-b-elisha» s d m) :
    m=4 ∧ ¬test «rabbi-yishmael-b-elisha» d s m := by
  simp [test,«rabbi-yehudah-b-ilai»,«rabbi-yishmael-b-elisha»] at * <;> grind

end Talmud.HeatPhraseAllocation
