import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 37b:9. Rava asks Rav Nahman about a baraita denying retroactive designation even for an eruv.
MODEL: Number the five candidates one through five. Assume one choice i at time t for a boundary d marking nightfall. Check eligibility of a candidate j without attributing a ruling to Rav Nahman.
-/
namespace Talmud.FiveWayEruvChoice
open Catalog

def test (v w : Person) (i j t d : Nat) := v=«rava» ∧ w=«rav-nachman-b-yaakov» ∧ (1≤i ∧ i≤5 ∧ i=j ∧ t<d)

theorem criterion (i j k t d : Nat) (q : test «rava» «rav-nachman-b-yaakov» i j t d) :
    test «rava» «rav-nachman-b-yaakov» i k t d ↔ k=j := by
  simp [test,«rava»,«rav-nachman-b-yaakov»] at * <;> grind

theorem boundary (i j t d x : Nat) (q : test «rava» «rav-nachman-b-yaakov» i j t d) :
    ¬test «rava» «rav-nachman-b-yaakov» i j (t+x) d ↔ d-t≤x := by
  simp [test,«rava»,«rav-nachman-b-yaakov»] at * <;> grind

end Talmud.FiveWayEruvChoice
