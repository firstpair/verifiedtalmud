import VerifiedTalmud.Catalog

/-!
SOURCE: Chagigah 8b:16-17. Ravin reports Rabbi Yohanan’s five plus five case and the Gemara distinguishes specified intention from silence.
MODEL: Fix ten designated offerings and five on the first day. Model x of the rest offered the next day and y left, with a positive continuation requiring specification s. No duty to complete on that day is assumed.
-/
namespace Talmud.TenFestivalOfferings
open Catalog

def test (v w : Person) (s : Prop) (x y : Nat) := v=«ravin» ∧ w=«rabbi-yochanan-b-napacha» ∧ (x+y=5 ∧ (0<x → s))

theorem criterion (s : Prop) (x y : Nat) (q : test «ravin» «rabbi-yochanan-b-napacha» s x y) :
    (¬s → y=5) ∧ (y=0 → s ∧ x=5) := by
  simp [test,«ravin»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (s : Prop) (x y k : Nat) (q : test «ravin» «rabbi-yochanan-b-napacha» s x y) (h : 0<k) :
    test «ravin» «rabbi-yochanan-b-napacha» s (x+k) (y-k) ↔ s ∧ k≤y := by
  simp [test,«ravin»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.TenFestivalOfferings
