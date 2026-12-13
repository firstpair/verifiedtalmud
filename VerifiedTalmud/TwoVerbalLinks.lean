import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 3a:1-3. Rav Yitzḥak bar Avdimi’s derivation uses hena and then zimma.
MODEL: Track reachability along this argument alone, allowing the first comparison to establish the prohibition and the second to extend its consequences.
-/
namespace Talmud.TwoVerbalLinks
open Catalog

def test (v : Person) (hena zimma prohibition consequence : Prop) := v=«rav-yitzhak-b-avudimi» ∧ (prohibition ↔ hena) ∧ (consequence ↔ prohibition ∧ zimma)

theorem criterion (h z p c : Prop) (a : test «rav-yitzhak-b-avudimi» h z p c) :
    (p ∧ ¬c) ↔ h ∧ ¬z := by
  simp [test] at * <;> grind

theorem boundary (h z p c : Prop) (a : test «rav-yitzhak-b-avudimi» h z p c) :
    (¬p → ¬c) ∧ (c → h ∧ z) := by
  simp [test] at * <;> grind

end Talmud.TwoVerbalLinks
