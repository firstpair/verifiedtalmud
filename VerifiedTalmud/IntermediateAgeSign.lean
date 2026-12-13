import VerifiedTalmud.Catalog

/-!
SOURCE: Niddah 46a:4. Rav Naḥman cites Yose son of Yehuda’s dissent in the intermediate period against agreement at the early and late examples.
MODEL: Use whole completed years plus a day at ages nine through eleven and thirteen onward. Omit the unresolved twelfth-year boundary.
-/
namespace Talmud.IntermediateAgeSign
open Catalog

def test (v : Person) (dissenter : Person) (minority : Prop) (years : Nat) := v=«rav-nachman-b-yaakov» ∧ dissenter=«rabbi-yose-b-yehudah» ∧ (13≤years ∨ minority ∧ 9≤years ∧ years<12)

theorem criterion (a : Nat) :
    test «rav-nachman-b-yaakov» «rabbi-yose-b-yehudah» True a ∧ ¬test «rav-nachman-b-yaakov» «rabbi-yose-b-yehudah» False a ↔ 9≤a ∧ a≤11 := by
  simp [test,«rav-nachman-b-yaakov»,«rabbi-yose-b-yehudah»] at * <;> grind

theorem boundary (a k : Nat) (_h : test «rav-nachman-b-yaakov» «rabbi-yose-b-yehudah» True a) (_n : ¬test «rav-nachman-b-yaakov» «rabbi-yose-b-yehudah» False a) :
    test «rav-nachman-b-yaakov» «rabbi-yose-b-yehudah» False (a+k) ↔ 13-a≤k := by
  simp [test,«rav-nachman-b-yaakov»,«rabbi-yose-b-yehudah»] at * <;> grind

end Talmud.IntermediateAgeSign
