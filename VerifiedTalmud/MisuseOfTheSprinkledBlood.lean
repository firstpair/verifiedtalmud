import VerifiedTalmud.Catalog
/-! 59a:19. Rabbi Meir and Rabbi Shimon hold one is liable for misuse of the blood in the channel. The first flag is their view; the second that benefit was derived. Rabbi Shimon is taken to be Rabbi Shimon bar Yoḥai. The Rabbis say there is no misuse with it. -/
namespace Talmud.MisuseOfTheSprinkledBlood
open Catalog

def words : List String := ["אלו", "ואלו", "מתערבין", "באמה", "ויוצאין", "וכו'", "תנו", "רבנן", "מועלין", "בדמים", "דברי", "ר'", "מאיר", "ור'", "שמעון", "וחכ\"א", "אין", "מועלין", "בהן"]

abbrev misuseLiable (meirAndShimon derivedBenefit : Bool) := meirAndShimon && derivedBenefit

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 11).take 2 = ["ר'", "מאיר"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 13).take 2 = ["ור'", "שמעון"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 8).take 7 = ["מועלין", "בדמים", "דברי", "ר'", "מאיר", "ור'", "שמעון"]) ∧
    (misuseLiable true b = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 16).take 3 = ["אין", "מועלין", "בהן"]) ∧
    (misuseLiable false b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.MisuseOfTheSprinkledBlood
