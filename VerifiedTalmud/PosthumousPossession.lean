import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 50b:9. Rav Yosef supplies three years of possession after the husband’s death to support the alternative purchase plea.
MODEL: Track duration only with whole years on either side. No inference of title from elapsed time alone.
-/
namespace Talmud.PosthumousPossession
open Catalog

def test (v : Person) (total earlier : Nat) := v=«rav-yosef-b-chiyya» ∧ earlier+3≤total

theorem failure (t e : Nat) (h : e≤t) :
    (3≤t ∧ ¬test «rav-yosef-b-chiyya» t e) ↔ 3≤t ∧ t-e<3 := by
  simp [test] at * <;> omega

theorem extension (t e n : Nat) :
    test «rav-yosef-b-chiyya» (t+n) e ↔ e+3-t≤n := by
  simp [test] at * <;> omega

end Talmud.PosthumousPossession
