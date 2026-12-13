import VerifiedTalmud.Catalog

/-!
SOURCE: Beitzah 16a:17. Rav distinguishes small salted fish and Rav Yosef contrasts their roasting with a composite preparation.
MODEL: Track the preliminary exemption for the fish and the more specific roasted-fish route for the eruv. Exclude the stated composite from that route.
-/
namespace Talmud.SaltedFishPreparation
open Catalog

def test (v : Person) (s r c : Prop) := v=«rav» ∧ s ∨ v=«rav-yosef-b-chiyya» ∧ s ∧ r ∧ ¬c

theorem criterion (s r c : Prop) :
    test «rav» s r c ∧ ¬test «rav-yosef-b-chiyya» s r c ↔ s ∧ (¬r ∨ c) := by
  simp [test,«rav»,«rav-yosef-b-chiyya»] at * <;> grind

theorem boundary (r c : Prop) :
    test «rav-yosef-b-chiyya» True r c ∧ ¬test «rav-yosef-b-chiyya» True c r ↔ r ∧ ¬c := by
  simp [test,«rav»,«rav-yosef-b-chiyya»] at * <;> grind

end Talmud.SaltedFishPreparation
