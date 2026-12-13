import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 162a:2-3. Rav Amram infers disregard of the last line from acceptance of one blank line and rejection of two.
MODEL: Treat a trailing block as unusable evidence. Test the inferred cutoff without assuming any actual alteration.
-/
namespace Talmud.FinalLineRule
open Catalog

def test (v : Person) (ignored gap : Nat) := v=«rav-amram» ∧ gap≤ignored

theorem inference (k : Nat) :
    (test «rav-amram» k 1 ∧ ¬test «rav-amram» k 2) ↔ k=1 := by
  simp [test] at * <;> omega

theorem generic (k n g : Nat) (h : test «rav-amram» k n) (p : ¬test «rav-amram» k (n+1)) :
    test «rav-amram» k g ↔ g≤n := by
  simp [test] at * <;> omega

end Talmud.FinalLineRule
