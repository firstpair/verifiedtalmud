import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 101b:13-15. The five at Rav Pappa and Rav Huna son of Rav Yehoshua’s proceeding serve publicity beyond the three required.
MODEL: Use numbers of available qualified participants and treat five as the publicity target, not an enhanced legal minimum.
-/
namespace Talmud.PublicHalitzaSupplement
open Catalog

def test (v w : Person) (p : Prop) (n : Nat) := v=«rav-pappa» ∧ w=«rav-huna-b-r-yehoshua» ∧ (3≤n ∧ (p → 5≤n))

theorem criterion (n : Nat) :
    test «rav-pappa» «rav-huna-b-r-yehoshua» False n ∧ ¬test «rav-pappa» «rav-huna-b-r-yehoshua» True n ↔ n=3 ∨ n=4 := by
  simp [test,«rav-pappa»,«rav-huna-b-r-yehoshua»] at * <;> omega

theorem boundary (n k : Nat) (q : test «rav-pappa» «rav-huna-b-r-yehoshua» False n) :
    test «rav-pappa» «rav-huna-b-r-yehoshua» True (n+k) ↔ 5-n≤k ∧ 5-n≤2 := by
  simp [test,«rav-pappa»,«rav-huna-b-r-yehoshua»] at * <;> omega

end Talmud.PublicHalitzaSupplement
