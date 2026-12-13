import VerifiedTalmud.Catalog

/-!
SOURCE: Niddah 20b:3-4. Rabbi Zeira compares his limitations with Rabbah’s abstention despite greater familiarity.
MODEL: Interpret the a fortiori as a monotone competence threshold t for willingness to judge in the comparison, not a claim of automatic expertise. Let z and r represent the relative measures assumed by the argument.
-/
namespace Talmud.ZeiraRabbahComparison
open Catalog

def test (v w : Person) (z r t : Nat) := v=«rav-zera» ∧ w=«rabbah-b-nachmani» ∧ (z≤r ∧ r<t)

theorem criterion (z r t : Nat) (h : test «rav-zera» «rabbah-b-nachmani» z r t) :
    z<t ∧ r-z<t-z := by
  simp [test,«rav-zera»,«rabbah-b-nachmani»] at * <;> omega

theorem boundary (z r t k : Nat) (h : test «rav-zera» «rabbah-b-nachmani» z r t) :
    t≤z+k ↔ (r-z)+(t-r)≤k := by
  simp [test,«rav-zera»,«rabbah-b-nachmani»] at * <;> omega

end Talmud.ZeiraRabbahComparison
