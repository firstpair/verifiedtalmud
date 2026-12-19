import VerifiedTalmud.Catalog
/-! 88b:1–2. The flag says whether an elder. Not conceded. -/
namespace Talmud.RebelliousElderNotForgiven
open Catalog

def paragraph1 : List String := ["בן", "סורר", "ומורה", "שרצו", "אביו", "ואמו", "למחול", "לו", "מוחלין", "לו"]
def paragraph2 : List String := ["זקן", "ממרא", "שרצו", "בית", "דינו", "למחול", "לו", "מוחלין", "לו", "וכשבאתי", "אצל", "חבירי", "שבדרום", "על", "שנים", "הודו", "לי", "על", "זקן", "ממרא", "לא", "הודו", "לי", "כדי", "שלא", "ירבו", "מחלוקת", "בישראל", "תיובתא"]

def words : List String := paragraph1 ++ paragraph2
abbrev forgivable4283 (elder : Bool) : Bool := !elder

theorem textualCase  :
    ((words.drop 0).take 10 = ["בן", "סורר", "ומורה", "שרצו", "אביו", "ואמו", "למחול", "לו", "מוחלין", "לו"]) ∧
    (forgivable4283 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 27).take 6 = ["על", "זקן", "ממרא", "לא", "הודו", "לי"]) ∧
    (forgivable4283 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RebelliousElderNotForgiven
