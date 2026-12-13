import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 55a:2-3. Rabbi Elazar son of Rabbi Yose reports ten dried figs for ninety fresh. Rabbi Elazar distinguishes restoration of size.
MODEL: Use equal original fruit size, integral units and the test of a tenth of the combined equivalent size. Compare original size with recoverable size.
-/
namespace Talmud.RestorableFigs
open Catalog

def test (v : Person) (fresh dry recovered : Nat) := 90*fresh≤90*(if v=«rabbi-elazar-b-yose» then fresh else dry+recovered)

theorem discriminate (f d r : Nat) :
    test «rabbi-elazar-b-yose» f d r ∧ ¬test «rabbi-elazar-b-pedat» f d r ↔ d+r<f := by
  simp [test,«rabbi-elazar-b-yose»,«rabbi-elazar-b-pedat»] at * <;> omega

theorem restoration (f d : Nat) :
    test «rabbi-elazar-b-pedat» f d (f-d) ∧ (test «rabbi-elazar-b-pedat» f d 0 ↔ f≤d) := by
  simp [test,«rabbi-elazar-b-yose»,«rabbi-elazar-b-pedat»]; omega

end Talmud.RestorableFigs
