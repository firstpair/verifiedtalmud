import VerifiedTalmud.Catalog

/-!
SOURCE: Zevachim 64a:5-7. Rabbi Yoḥanan states more than thirty cubits. The question about more than thirty-one is answered by excluding occupied space.
MODEL: Measure the two bounds and the omitted span in sixths of a cubit. Compare lower bounds, not an exact reconstructed layout.
-/
namespace Talmud.PriestlyDistance
open Catalog

def test (v : Person) (gross occupied : Nat) := v=«rabbi-yochanan-b-napacha» ∧ 180<gross-occupied

theorem margin (g n : Nat) :
    test «rabbi-yochanan-b-napacha» g n ↔ 180+n<g := by
  simp [test] at * <;> omega

theorem sufficient (n : Nat) :
    (∀ g, 186<g → test «rabbi-yochanan-b-napacha» g n) ↔ n≤6 := by
  constructor
  · intro h; have a:=h 187 (by decide); simp [test] at a; omega
  · intro h g k; simp [test]; omega

end Talmud.PriestlyDistance
