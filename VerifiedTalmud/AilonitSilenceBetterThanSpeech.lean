import VerifiedTalmud.Catalog
/-! 46b:5–6. The first flag marks Rabbi Yehuda’s view, the second a divorce because she was an ailonit. Rabbi Yehuda forbids remarriage; under the Rabbis the man may remarry her whatever the ground. The first flag marks children from her second husband, the second her claim. Rabbi Yehuda lets him answer that her silence is better than her speech whenever she presses the claim. -/
namespace Talmud.AilonitSilenceBetterThanSpeech
open Catalog

def paragraph5 : List String := ["מתני׳", "המוציא", "את", "אשתו", "משום", "אילונית", "רבי", "יהודה", "אומר", "לא", "יחזיר", "וחכמים", "אומרים", "יחזיר"]
def paragraph6 : List String := ["נישאת", "לאחר", "והיו", "לה", "בנים", "הימנו", "והיא", "תובעת", "כתובתה", "אמר", "רבי", "יהודה", "אומר", "לה", "שתיקותיך", "יפה", "מדיבוריך:"]

def words : List String := paragraph5 ++ paragraph6
abbrev mayRemarry (followsYehuda asAilonit : Bool) : Bool := !(followsYehuda && asAilonit)
abbrev silenceBetter (hadChildren claims : Bool) : Bool := hadChildren && claims

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 6).take 2 = ["רבי", "יהודה"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 11).take 3 = ["וחכמים", "אומרים", "יחזיר"]) ∧
    (mayRemarry false a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 26).take 4 = ["אומר", "לה", "שתיקותיך", "יפה"]) ∧
    (silenceBetter true c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.AilonitSilenceBetterThanSpeech
