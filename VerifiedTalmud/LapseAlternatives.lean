import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 62b:10. Rava’s question to Rav Naḥman entertains one or two offerings, never exemption.
MODEL: Test repeated independent cases under one uniform answer. Treat the alternatives as unresolved.
-/
namespace Talmud.LapseAlternatives
open Catalog

def test (v : Person) (answerer : Person) (cases total : Nat) := v=«rava» ∧ answerer=«rav-nachman-b-yaakov» ∧ (total=cases ∨ total=2*cases)

theorem exemption (c t : Nat) (h : test «rava» «rav-nachman-b-yaakov» c t) :
    t=0 ↔ c=0 := by
  simp [test,«rava»,«rav-nachman-b-yaakov»] at * <;> omega

theorem collision (a b n : Nat) (h : test «rava» «rav-nachman-b-yaakov» a n) (k : test «rava» «rav-nachman-b-yaakov» b n) (lt : a<b) :
    b=2*a ∧ n=b := by
  simp [test,«rava»,«rav-nachman-b-yaakov»] at * <;> omega

end Talmud.LapseAlternatives
