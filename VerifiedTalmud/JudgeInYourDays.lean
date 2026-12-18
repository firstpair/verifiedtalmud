import VerifiedTalmud.Catalog
/-! 25b:3. The flag says whether the judge is of his days. Do not say former days were better. -/
namespace Talmud.JudgeInYourDays
open Catalog

def words : List String := ["ואומר", "(דברים", "יז,", "ט)", "ובאת", "אל", "הכהנים", "הלוים", "ואל", "השופט", "אשר", "יהיה", "בימים", "ההם", "וכי", "תעלה", "על", "דעתך", "שאדם", "הולך", "אצל", "הדיין", "שלא", "היה", "בימיו", "הא", "אין", "לך", "לילך", "אלא", "אצל", "שופט", "שבימיו", "ואומר", "(קהלת", "ז,", "י)", "אל", "תאמר", "מה", "היה", "שהימים", "הראשונים", "היו", "טובים", "מאלה:"]

abbrev authority3297 (contemporary : Bool) : Bool := contemporary

theorem textualCase  :
    ((words.drop 25).take 8 = ["הא", "אין", "לך", "לילך", "אלא", "אצל", "שופט", "שבימיו"]) ∧
    (authority3297 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 37).take 9 = ["אל", "תאמר", "מה", "היה", "שהימים", "הראשונים", "היו", "טובים", "מאלה:"]) ∧
    (authority3297 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.JudgeInYourDays
