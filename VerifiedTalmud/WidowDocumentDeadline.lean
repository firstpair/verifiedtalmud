import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 104a:17. Rabbi Yose’s reported limit admits a document exception. Rabbi Elazar retains the twenty-five-year limit even with the document.
MODEL: Use elapsed whole years and an exclusive twenty-five-year cutoff. Other collection conditions are fixed.
-/
namespace Talmud.WidowDocumentDeadline
open Catalog

def test (v : Person) (years : Nat) (document : Prop) := v=«rabbi-yose-b-chalafta» ∧ (document ∨ years<25) ∨ v=«rabbi-elazar-b-pedat» ∧ years<25

theorem criterion (y : Nat) (d : Prop) :
    test «rabbi-yose-b-chalafta» y d ∧ ¬test «rabbi-elazar-b-pedat» y d ↔ d ∧ 25≤y := by
  simp [test,«rabbi-yose-b-chalafta»,«rabbi-elazar-b-pedat»] at * <;> grind

theorem boundary (y k : Nat) (d : Prop) (_h : test «rabbi-elazar-b-pedat» y d) :
    test «rabbi-yose-b-chalafta» (y+k) d ∧ ¬test «rabbi-elazar-b-pedat» (y+k) d ↔ d ∧ 25-y≤k := by
  simp [test,«rabbi-yose-b-chalafta»,«rabbi-elazar-b-pedat»] at * <;> grind

end Talmud.WidowDocumentDeadline
