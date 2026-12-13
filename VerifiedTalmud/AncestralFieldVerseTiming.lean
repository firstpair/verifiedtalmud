import VerifiedTalmud.Catalog

/-!
SOURCE: Gittin 48a:8-10. Rabbi Meir and Rabbi Yehuda apply the verse at different stages in the purchase of a paternal field.
MODEL: Test the case for which each uses the verse, without inferring an opposing final ruling. Death and dedication have distinct dates after sale.
-/
namespace Talmud.AncestralFieldVerseTiming
open Catalog

def test (v : Person) (s d g : Nat) := s<d ∧ s<g ∧ (v=«rabbi-meir» ∧ d<g ∨ v=«rabbi-yehudah-b-ilai» ∧ g<d)

theorem criterion (s d g : Nat) :
    test «rabbi-meir» s d g ∨ test «rabbi-yehudah-b-ilai» s d g ↔ s<min d g ∧ d≠g := by
  simp [test,«rabbi-meir»,«rabbi-yehudah-b-ilai»] at * <;> omega

theorem boundary (s d g t : Nat) (h : test «rabbi-meir» s d g) :
    test «rabbi-yehudah-b-ilai» s (d+t) g ↔ g-d<t := by
  simp [test,«rabbi-meir»,«rabbi-yehudah-b-ilai»] at * <;> omega

end Talmud.AncestralFieldVerseTiming
