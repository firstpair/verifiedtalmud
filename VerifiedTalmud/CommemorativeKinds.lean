import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 114b:10. Rav Yosef requires two kinds of meat for the two commemorations, unlike the fish and egg example.
MODEL: Count distinct kinds, with each additional kind counted once. Compare the meat condition with a bare two-food count.
-/
namespace Talmud.CommemorativeKinds
open Catalog

def test (v : Person) (meat other : Nat) := v=«rav-yosef-b-chiyya» ∧ 2≤meat ∧ 2≤meat+other

theorem shortfall (m o : Nat) :
    2≤m+o ∧ ¬test «rav-yosef-b-chiyya» m o ↔ (m=0 ∧ 2≤o) ∨ (m=1 ∧ 1≤o) := by
  simp [test] at * <;> omega

theorem replaceKinds (m o x : Nat) (_h : x≤o) :
    test «rav-yosef-b-chiyya» (m+x) (o-x) ↔ 2-m≤x := by
  simp [test] at * <;> omega

end Talmud.CommemorativeKinds
