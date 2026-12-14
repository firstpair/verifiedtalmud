import VerifiedTalmud.Catalog
/-! 54a:7. Use instants for the start of the report, his death and the end the report would have reached. Each flag records whether a source places the Ark in the wood chamber. Rav Naḥman bar Yitzḥak reads the story as agreeing. -/
namespace Talmud.ArkUnderThePavement
open Catalog

def words : List String := ["אמר", "רב", "נחמן", "תנא", "וחכמים", "אומרים", "ארון", "בלשכת", "דיר", "העצים", "היה", "גנוז", "אמר", "רב", "נחמן", "בר", "יצחק", "אף", "אנן", "נמי", "תנינא", "מעשה", "בכהן", "אחד", "שהיה", "מתעסק", "וראה", "רצפה", "משונה", "מחברותיה", "ובא", "והודיע", "את", "חבירו", "ולא", "הספיק", "לגמור", "את", "הדבר", "עד", "שיצתה", "נשמתו", "וידעו", "ביחוד", "ששם", "ארון", "גנוז"]

abbrev agrees (a b : Bool) := a == b

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 0).take 4 = ["אמר", "רב", "נחמן", "תנא"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 14).take 3 = ["נחמן", "בר", "יצחק"]) else
  false

theorem textualCase (s d f : Nat) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 34).take 8 = ["ולא", "הספיק", "לגמור", "את", "הדבר", "עד", "שיצתה", "נשמתו"]) ∧
    (s ≤ d → d < f → s < f) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 17).take 4 = ["אף", "אנן", "נמי", "תנינא"]) ∧
    (agrees a b = true ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.ArkUnderThePavement
