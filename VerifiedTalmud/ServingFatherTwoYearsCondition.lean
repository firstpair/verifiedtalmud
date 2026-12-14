import VerifiedTalmud.Catalog
/-! 76a:3–4. The flags mark Rabbi Meir’s view, a doubled condition (stated both ways), and fulfilment. Rabbi Meir: without a doubled condition the bill of divorce is valid even if she did not serve his father for two years. The Rabbis make the bill depend on fulfilment alone, doubled or not. Rabban Shimon ben Gamliel (written רשב"ג) adds that every condition in Scripture is doubled; as the colleague of Rabbi Meir he is Rabban Shimon ben Gamliel II. -/
namespace Talmud.ServingFatherTwoYearsCondition
open Catalog

def paragraph3 : List String := ["ת\"ר", "הרי", "זה", "גיטך", "על", "מנת", "שתשמשי", "את", "אבא", "שתי", "שנים", "ועל", "מנת", "שתניקי", "את", "בני", "שתי", "שנים", "אע\"פ", "שלא", "נתקיים", "התנאי", "הרי", "זה", "גט", "לפי", "שלא", "אמר", "לה", "אם", "תשמשי", "אם", "לא", "תשמשי", "אם", "תניקי", "ואם", "לא", "תניקי", "דברי", "רבי", "מאיר"]
def paragraph4 : List String := ["וחכ\"א", "נתקיים", "התנאי", "ה\"ז", "גט", "ואם", "לאו", "אינו", "גט", "רשב\"ג", "אומר", "אין", "לך", "תנאי", "בכתובים", "שאינו", "כפול"]

def words : List String := paragraph3 ++ paragraph4
abbrev divorceValid (meirView doubled fulfilled : Bool) := (meirView && !doubled) || fulfilled

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 39).take 3 = ["דברי", "רבי", "מאיר"]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 51).take 3 = ["רשב\"ג", "אומר", "אין"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 18).take 7 = ["אע\"פ", "שלא", "נתקיים", "התנאי", "הרי", "זה", "גט"]) ∧
    (divorceValid true false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d f : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 43).take 8 = ["נתקיים", "התנאי", "ה\"ז", "גט", "ואם", "לאו", "אינו", "גט"]) ∧
    (divorceValid false d f = f) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases f <;> decide

end Talmud.ServingFatherTwoYearsCondition
