import VerifiedTalmud.Catalog

/-!
SOURCE: Sotah 40a:9. Rabbi Abbahu reassures Rabbi Hiyya bar Abba by comparing a crowd at small wares with the seller of gems.
MODEL: Construct a possible demand explanation using positive prices l and g and a common budget b. This is an illustration of why a crowd need not rank intrinsic worth, not a pricing claim about either teaching.
-/
namespace Talmud.AudienceValueInference
open Catalog

def test (v w : Person) (l g b : Nat) := v=«rabbi-abahu» ∧ w=«rabbi-chiyya-b-abba» ∧ (0<l ∧ l≤b ∧ b<g)

theorem criterion (l g b : Nat) (q : test «rabbi-abahu» «rabbi-chiyya-b-abba» l g b) :
    l<g ∧ ¬test «rabbi-abahu» «rabbi-chiyya-b-abba» g l b := by
  simp [test,«rabbi-abahu»,«rabbi-chiyya-b-abba»] at * <;> grind

theorem boundary (l g b d : Nat) (q : test «rabbi-abahu» «rabbi-chiyya-b-abba» l g b) :
    test «rabbi-abahu» «rabbi-chiyya-b-abba» l g (b+d) ↔ d<g-b := by
  simp [test,«rabbi-abahu»,«rabbi-chiyya-b-abba»] at * <;> grind

end Talmud.AudienceValueInference
