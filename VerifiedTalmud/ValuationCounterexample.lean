import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 136b:4-5. Rav Ḥisda limits the scope of Rabbi Yehuda’s classification by the absence of a corresponding valuation.
MODEL: Assume a universal reading would entail the valuation. Model the logical test alone.
-/
namespace Talmud.ValuationCounterexample
open Catalog

def test (v : Person) (authority : Person) (universal valuation : Prop) := v=«rav-chisda» ∧ authority=«rabbi-yehudah-b-ilai» ∧ (universal → valuation)

theorem reject (u x : Prop) (h : test «rav-chisda» «rabbi-yehudah-b-ilai» u x) (k : ¬x) :
    ¬u ∧ ¬test «rav-chisda» «rabbi-yehudah-b-ilai» True x := by
  simp [test,«rav-chisda»,«rabbi-yehudah-b-ilai»] at * <;> grind

theorem insufficient (x : Prop) :
    (test «rav-chisda» «rabbi-yehudah-b-ilai» True x ∧ test «rav-chisda» «rabbi-yehudah-b-ilai» False x) ↔ x := by
  simp [test,«rav-chisda»,«rabbi-yehudah-b-ilai»] at * <;> grind

end Talmud.ValuationCounterexample
