import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 31b:15. Rav Safra divided the venture before two. Rabba bar Rav Huna demands three in the first alternative.
MODEL: Compare the recorded attendance and requested panel as minima, not a finding that two suffice. Leave subsequent alternatives open.
-/
namespace Talmud.DivisionPanel
open Catalog

def test (v : Person) (present : Nat) := (if v=«rav-safra» then 2 else 3)≤present

theorem gap (n : Nat) :
    (test «rav-safra» n ∧ ¬test «rabbah-b-rav-huna» n) ↔ n=2 := by
  simp [test,«rav-safra»,«rabbah-b-rav-huna»] at * <;> omega

theorem replacement (a b : Nat) (h : a≤2) :
    test «rabbah-b-rav-huna» (2-a+b) ↔ a+1≤b := by
  simp [test,«rav-safra»,«rabbah-b-rav-huna»] at * <;> omega

end Talmud.DivisionPanel
