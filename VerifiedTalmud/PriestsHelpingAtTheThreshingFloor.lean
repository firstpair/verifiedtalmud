import VerifiedTalmud.Catalog
/-! 26b:18–20. The flags mark that terumah or tithe is given as wages and that it is a sacred gift. They profane it only when both hold. The flags mark the risk that one would separate from exempt produce for obligated produce and that the Sages wished to fine. Because of the risk the fine was not imposed. -/
namespace Talmud.PriestsHelpingAtTheThreshingFloor
open Catalog

def paragraph18 : List String := ["תנו", "רבנן", "הכהנים", "והלוים", "והעניים", "המסייעים", "בבית", "הרועים", "ובבית", "הגרנות", "ובבית", "המטבחים", "אין", "נותנין", "להם", "תרומה", "ומעשר", "בשכרן", "ואם", "עושין", "כן", "חיללו", "ועליהן", "הכתוב", "אומר", "(מלאכי", "ב,", "ח)", "שחתם", "ברית", "הלוי", "ואומר", "(במדבר", "יח,", "לב)", "ואת", "קדשי", "בני", "ישראל", "לא", "תחללו", "ולא", "תמותו"]
def paragraph19 : List String := ["מאי", "ואומר", "וכי", "תימא", "מיתה", "לא", "ת\"ש", "ואת", "קדשי", "בני", "ישראל", "לא", "תחללו", "ולא", "תמותו"]
def paragraph20 : List String := ["ובקשו", "חכמים", "לקונסן", "ולהיות", "מפרישין", "עליהן", "תרומה", "משלם", "ומפני", "מה", "לא", "קנסום", "דלמא", "אתי", "לאפרושי", "מן", "הפטור", "על", "החיוב"]

def words : List String := paragraph18 ++ paragraph19 ++ paragraph20
abbrev profaned (givenAsWages sacredGift : Bool) : Bool := givenAsWages && sacredGift
abbrev fineImposed (riskOfWrongSeparation sagesWanted : Bool) : Bool := sagesWanted && !riskOfWrongSeparation

theorem textualCase (w s : Bool) :
    ((words.drop 12).take 6 = ["אין", "נותנין", "להם", "תרומה", "ומעשר", "בשכרן"]) ∧
    (profaned w s = true ↔ w = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases s <;> decide

theorem consequence (s : Bool) :
    ((words.drop 70).take 7 = ["דלמא", "אתי", "לאפרושי", "מן", "הפטור", "על", "החיוב"]) ∧
    (fineImposed true s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.PriestsHelpingAtTheThreshingFloor
