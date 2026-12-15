import VerifiedTalmud.Catalog
/-! 83b:16. The first flag marks the ruling reached by reasoning, the second that a baraita teaches it. He says both hold: we learned it too. Rabbi Eliezer’s; the ruling is reasoned and taught, so it is corroborated. -/
namespace Talmud.WeTooLearnedItRabbiEliezer
open Catalog

def words : List String := ["אר\"נ", "בר", "יצחק", "אף", "אנן", "נמי", "תנינא", "רבי", "אליעזר", "אומר"]

abbrev corroborated (reasoned taught : Bool) : Bool := reasoned && taught

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 0).take 3 = ["אר\"נ", "בר", "יצחק"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 7).take 2 = ["רבי", "אליעזר"]) else
  false

theorem textualCase (r t : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 3).take 4 = ["אף", "אנן", "נמי", "תנינא"]) ∧
    (corroborated r t = true ↔ r = true ∧ t = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases t <;> decide

theorem consequence  :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 7).take 3 = ["רבי", "אליעזר", "אומר"]) ∧
    (corroborated true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WeTooLearnedItRabbiEliezer
