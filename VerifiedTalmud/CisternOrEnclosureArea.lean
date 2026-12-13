import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 22a:8-10. The question asks whether Rabbi Yehuda measures the cistern alone or the whole enclosure.
MODEL: Use five thousand square cubits for two beit se’a and add the nonoverlapping surrounding space y to cistern area x. The wider area test is a possibility, not a final ruling.
-/
namespace Talmud.CisternOrEnclosureArea
open Catalog

def test (v : Person) (u : Prop) (x y : Nat) := v=«rabbi-yehudah-b-ilai» ∧ (x≤5000 ∧ (u → x+y≤5000))

theorem criterion (x y : Nat) :
    test «rabbi-yehudah-b-ilai» False x y ∧ ¬test «rabbi-yehudah-b-ilai» True x y ↔ x≤5000 ∧ 5000-x<y := by
  simp [test] at * <;> grind

theorem boundary (x y k : Nat) (h : test «rabbi-yehudah-b-ilai» True x y) :
    test «rabbi-yehudah-b-ilai» True x (y+k) ↔ k≤5000-x-y := by
  simp [test] at * <;> omega

end Talmud.CisternOrEnclosureArea
