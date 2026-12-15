import VerifiedTalmud.Catalog
/-! 26a:26–27. The first flag marks that the sources are exempt from the offering for hearing a voice, the second that the target is exempt too. An individual is not exempt, so the derivation is blocked. The first flag marks that the sources have a female offering, the second that the target does. The community never brings a female offering, so it cannot follow them. -/
namespace Talmud.ThreeLeniencesAgainstDerivingKnowing
open Catalog

def paragraph26 : List String := ["איכא", "למיפרך", "מה", "לנשיא", "וצבור", "שכן", "אינן", "בשמיעת", "קול", "תאמר", "ביחיד", "שישנו", "בשמיעת", "קול"]
def paragraph27 : List String := ["לא", "נכתוב", "קרא", "ידיעה", "גבי", "צבור", "ותיתי", "מידיעה", "דיחיד", "ונשיא", "איכא", "למיפרך", "מה", "ליחיד", "ונשיא", "שכן", "יש", "בקרבן", "נקבה", "תאמר", "בצבור", "שאין", "בקרבן", "נקבה"]

def words : List String := paragraph26 ++ paragraph27
abbrev blocked (sourcesLenient targetShares : Bool) : Bool := sourcesLenient && !targetShares
abbrev mayFollow (sourcesHaveFemale targetHasFemale : Bool) : Bool := !sourcesHaveFemale || targetHasFemale

theorem textualCase (t : Bool) :
    ((words.drop 5).take 4 = ["שכן", "אינן", "בשמיעת", "קול"]) ∧
    (blocked true t = !t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (c : Bool) :
    ((words.drop 33).take 5 = ["תאמר", "בצבור", "שאין", "בקרבן", "נקבה"]) ∧
    (mayFollow true c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.ThreeLeniencesAgainstDerivingKnowing
