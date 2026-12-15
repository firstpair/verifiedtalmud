import VerifiedTalmud.Catalog
/-! 30b:1. Index the reading Shabbat by zero and the following Friday by six. Keep the candidate Shabbat fixed while varying the date of the new moon. -/
namespace Talmud.FridayNewMoonAndTheFourthReading
open Catalog

def words : List String := ["ואיזו", "היא", "שבת", "רביעית", "כל", "שחל", "ר\"ח", "ניסן", "להיות", "בתוכה", "ואפילו", "בע\"ש:"]

abbrev inReadingWeek (offset : Nat) : Prop := offset < 7

theorem textualCase  :
    ((words.drop 0).take 12 = ["ואיזו", "היא", "שבת", "רביעית", "כל", "שחל", "ר\"ח", "ניסן", "להיות", "בתוכה", "ואפילו", "בע\"ש:"]) ∧
    (inReadingWeek 6 ∧ ¬ inReadingWeek 7) := by
  refine ⟨by decide, ?_⟩
  unfold inReadingWeek; omega

theorem consequence (d : Nat) :
    ((words.drop 4).take 8 = ["כל", "שחל", "ר\"ח", "ניסן", "להיות", "בתוכה", "ואפילו", "בע\"ש:"]) ∧
    ((inReadingWeek d ∧ ¬ inReadingWeek (d+1)) ↔ d = 6) := by
  refine ⟨by decide, ?_⟩
  unfold inReadingWeek; omega

end Talmud.FridayNewMoonAndTheFourthReading
