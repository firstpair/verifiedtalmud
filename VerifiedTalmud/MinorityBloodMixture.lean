import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 22a:8-9. Rabbi Yohanan introduces the verse behind Rabbi Yehuda’s non-nullification rule and notes that bull blood exceeds goat blood.
MODEL: Apply the non-nullification reading to positive portions of goat and bull blood. Let g be goat volume, b bull volume, and t total. The numerical minority is distinguished from legal nullification.
-/
namespace Talmud.MinorityBloodMixture
open Catalog

def test (v w : Person) (g b t : Nat) := v=«rabbi-yehudah-b-ilai» ∧ w=«rabbi-yochanan-b-napacha» ∧ (0<g ∧ g<b ∧ t=g+b)

theorem criterion (g b t : Nat) (p : test «rabbi-yehudah-b-ilai» «rabbi-yochanan-b-napacha» g b t) :
    2*g<t ∧ t<2*b ∧ t-b=g := by
  simp [test,«rabbi-yehudah-b-ilai»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (g b t k : Nat) (p : test «rabbi-yehudah-b-ilai» «rabbi-yochanan-b-napacha» g b t) :
    test «rabbi-yehudah-b-ilai» «rabbi-yochanan-b-napacha» (g+k) b (t+k) ↔ k<b-g := by
  simp [test,«rabbi-yehudah-b-ilai»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.MinorityBloodMixture
