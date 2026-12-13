import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yoma 1:1:10. Rabbi Tanhum bar Yudan contrasts Moses’ seven days with the appearance of the divine presence through Aaron.
MODEL: Test the hypothesis that a single minimum number of days officiating suffices to explain both accounts. Use one as the first service of Aaron and seven as the completed period of Moses. No claim about a causal effect of clothing.
-/
namespace Talmud.InitiationServiceContrast
open Catalog

def test (v : Person) (k : Nat) := v=«moses» ∧ 7<k ∨ v=«aaron» ∧ k≤1

theorem criterion (k : Nat) (h : test «aaron» k) :
    ¬test «moses» k ∧ 6≤7-k := by
  simp [test,«moses»,«aaron»] at * <;> grind

theorem boundary (k q : Nat) (h : test «moses» k) (f : test «aaron» q) :
    7≤k-q ∧ ¬test «aaron» k := by
  simp [test,«moses»,«aaron»] at * <;> grind

end Talmud.InitiationServiceContrast
