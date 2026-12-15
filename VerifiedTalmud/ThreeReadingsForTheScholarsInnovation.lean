import VerifiedTalmud.Catalog
/-! 7a:1–3. Keep the three spellings distinct despite their shared verbal frame. Locate the breastplate citation, the Lamentations citation and the final mishnaic expression. -/
namespace Talmud.ThreeReadingsForTheScholarsInnovation
open Catalog

def paragraph1 : List String := ["אלא", "מקום", "הניחו", "לו", "אבותיו", "להתגדר", "בו", "אף", "אני", "מקום", "הניחו", "לי", "אבותי", "להתגדר", "בו"]
def paragraph2 : List String := ["מכאן", "לתלמיד", "חכם", "שאמר", "דבר", "הלכה", "שאין", "מזיחין", "אותו", "ואמרי", "לה", "אין", "מזניחין", "אותו", "ואמרי", "לה", "אין", "מזחיחין", "אותו"]
def paragraph3 : List String := ["מאן", "דאמר", "מזיחין", "כדכתיב", "(שמות", "כח,", "כח)", "ולא", "יזח", "החשן", "ומאן", "דאמר", "אין", "מזניחין", "דכתיב", "(איכה", "ג,", "לא)", "כי", "לא", "יזנח", "לעולם", "ה'", "ומאן", "דאמר", "מזחיחין", "דתנן", "משרבו", "זחוחי", "הלב", "רבו", "מחלוקות", "בישראל"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev variants56 := [paragraph2[7]?,paragraph2[12]?,paragraph2[17]?]
abbrev ordered56 (a b : String) := paragraph3.idxOf a < paragraph3.idxOf b

theorem textualCase  :
    ((words.drop 21).take 3 = ["שאין", "מזיחין", "אותו"] ∧
     (words.drop 26).take 3 = ["אין", "מזניחין", "אותו"] ∧
     (words.drop 31).take 3 = ["אין", "מזחיחין", "אותו"]) ∧
    (variants56 = [some "מזיחין",some "מזניחין",some "מזחיחין"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 41).take 3 = ["ולא", "יזח", "החשן"] ∧
     (words.drop 52).take 4 = ["כי", "לא", "יזנח", "לעולם"] ∧
     (words.drop 61).take 3 = ["משרבו", "זחוחי", "הלב"]) ∧
    (ordered56 "יזח" "יזנח" ∧ ordered56 "יזנח" "זחוחי" ∧ paragraph3.idxOf "זחוחי" < paragraph3.length) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreeReadingsForTheScholarsInnovation
