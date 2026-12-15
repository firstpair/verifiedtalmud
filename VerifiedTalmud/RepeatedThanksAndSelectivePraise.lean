import VerifiedTalmud.Catalog
/-! 33b:16–17. The first coordinate records apparent dual authority. Limit the model to the two formulas explained here. Correct selective praise and vary the independent repetition issue. Leave the bird’s nest question aside. -/
namespace Talmud.RepeatedThanksAndSelectivePraise
open Catalog

def paragraph16 : List String := ["מתני׳", "האומר", "על", "קן", "צפור", "יגיעו", "רחמיך", "ועל", "טוב", "יזכר", "שמך", "מודים", "מודים", "משתקין", "אותו:"]
def paragraph17 : List String := ["גמ׳", "בשלמא", "מודים", "מודים", "משתקין", "אותו", "משום", "דמיחזי", "כשתי", "רשויות", "ועל", "טוב", "יזכר", "שמך", "נמי", "משמע", "על", "הטובה", "ולא", "על", "הרעה", "ותנן", "חייב", "אדם", "לברך", "על", "הרעה", "כשם", "שמברך", "על", "הטובה", "אלא", "על", "קן", "צפור", "יגיעו", "רחמיך", "מ\"ט"]

def words : List String := paragraph16 ++ paragraph17
abbrev silenceReason (repeated goodOnly : Bool) := (repeated, goodOnly)
abbrev intervene (r g : Bool) := (silenceReason r g).1 || (silenceReason r g).2

theorem textualCase (g : Bool) :
    ((words.drop 17).take 4 = ["מודים", "מודים", "משתקין", "אותו"] ∧
     (words.drop 21).take 4 = ["משום", "דמיחזי", "כשתי", "רשויות"]) ∧
    (intervene true g = true ∧ (silenceReason true g).2 = g) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (r : Bool) :
    ((words.drop 31).take 5 = ["על", "הטובה", "ולא", "על", "הרעה"] ∧
     (words.drop 37).take 9 = ["חייב", "אדם", "לברך", "על", "הרעה", "כשם", "שמברך", "על", "הטובה"]) ∧
    (intervene r true ≠ intervene r false ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.RepeatedThanksAndSelectivePraise
