import VerifiedTalmud.Catalog
/-! 56a:19–20. The flags mark that we follow Rabbi Meir (ר"מ) and that the cut is in a place that makes a blemish. With both, bloodletting is forbidden. The flags mark that the cut is in a blemish place and that one then slaughters the animal on account of that blemish. The Rabbis allow the cut unless both hold. Rabbi Shimon (ר"ש), who speaks next in the baraita, is taken to be Rabbi Shimon bar Yoḥai. -/
namespace Talmud.BloodlettingAFirstbornInABlemishPlace
open Catalog

def paragraph19 : List String := ["ת\"ר", "בכור", "שאחזו", "דם", "מקיזין", "אותו", "את", "הדם", "במקום", "שאין", "עושין", "בו", "מום", "ואין", "מקיזין", "את", "הדם", "במקום", "שעושין", "בו", "מום", "דברי", "ר\"מ"]
def paragraph20 : List String := ["וחכ\"א", "יקיז", "אף", "במקום", "שעושין", "בו", "מום", "ובלבד", "שלא", "ישחוט", "[על", "אותו", "מום]", "ר\"ש", "אומר"]

def words : List String := paragraph19 ++ paragraph20
abbrev meirMayLetBlood (meirView blemishPlace : Bool) : Bool := !(meirView && blemishPlace)
abbrev rabbisMayLetBlood (blemishPlace slaughtersOnIt : Bool) : Bool := !(blemishPlace && slaughtersOnIt)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 22).take 1 = ["ר\"מ"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 36).take 1 = ["ר\"ש"]) else
  false

theorem textualCase (m b : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 13).take 8 = ["ואין", "מקיזין", "את", "הדם", "במקום", "שעושין", "בו", "מום"]) ∧
    (meirMayLetBlood m b = false ↔ m = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases b <;> decide

theorem consequence (b s : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 30).take 3 = ["ובלבד", "שלא", "ישחוט"]) ∧
    (rabbisMayLetBlood b s = true ↔ b = false ∨ s = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases s <;> decide

end Talmud.BloodlettingAFirstbornInABlemishPlace
