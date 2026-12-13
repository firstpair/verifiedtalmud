import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 89a:4-5. Akiva invokes publicity at the festival. Yehuda distinguishes hearing from seeing and invokes written announcements.
MODEL: Test audience coverage alone, counting recipients of reports and direct witnesses with overlap. Assume direct witnesses also hear the news.
-/
namespace Talmud.HearingAndWitnessing
open Catalog

def test (v : Person) (present reached shared total : Nat) := v=«rabbi-akiva» ∧ present=total ∨ v=«rabbi-yehudah-b-ilai» ∧ present+reached=total+shared

theorem criterion (p r s t : Nat) (_h : test «rabbi-yehudah-b-ilai» p r s t) :
    test «rabbi-akiva» p r s t ↔ r=s := by
  simp [test,«rabbi-akiva»,«rabbi-yehudah-b-ilai»] at * <;> grind

theorem boundary (p r s t : Nat) (_h : test «rabbi-yehudah-b-ilai» p r s t) (_k : s≤r) :
    ¬test «rabbi-akiva» p r s t ↔ 0<t-p ∧ t-p=r-s := by
  simp [test,«rabbi-akiva»,«rabbi-yehudah-b-ilai»] at * <;> grind

end Talmud.HearingAndWitnessing
