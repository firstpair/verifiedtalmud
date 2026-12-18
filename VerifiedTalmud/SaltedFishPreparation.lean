import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Beitzah 16a:17. Rav distinguishes small salted fish and Rav Yosef contrasts their roasting with a composite preparation.
MODEL: Track the preliminary exemption for the fish and the more specific roasted-fish route for the eruv. Exclude the stated composite from that route.
-/
namespace Talmud.SaltedFishPreparation
open Catalog

def test (v : Person) (s r c : Prop) := v=«rav» ∧ s ∨ v=«rav-yosef-b-chiyya» ∧ s ∧ r ∧ ¬c

def attribution17 : List String := ["אמר", "רב", "אסי", "אמר", "רב", "דגים", "קטנים", "מלוחים", "אין", "בהם", "משום", "בשולי", "נכרים", "אמר", "רב", "יוסף", "ואם", "צלאן", "נכרי", "סומך", "עליהם", "משום", "ערובי", "תבשילין", "ואי", "עבדינהו", "נכרי", "כסא", "דהרסנא", "אסור"]

def participant (p : Person) : Bool :=
  if p = «rav-asi-beitzah-16a» then decide ((attribution17.drop 1).take 2 = ["רב", "אסי"]) else
  false

theorem criterion (s r c : Prop) :
    (participant «rav-asi-beitzah-16a» = true) ∧
    (test «rav» s r c ∧ ¬test «rav-yosef-b-chiyya» s r c ↔ s ∧ (¬r ∨ c)) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rav»,«rav-yosef-b-chiyya»] at * <;> grind

theorem boundary (r c : Prop) :
    (participant «rav-asi-beitzah-16a» = true) ∧
    (test «rav-yosef-b-chiyya» True r c ∧ ¬test «rav-yosef-b-chiyya» True c r ↔ r ∧ ¬c) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rav»,«rav-yosef-b-chiyya»] at * <;> grind

end Talmud.SaltedFishPreparation
