import VerifiedTalmud.Catalog
/-! 33a:18–19. The flags mark study of Mishna and study of Talmud. Bible study is a virtue but not a complete one; either of the other two is rewarded. The flags mark that Talmud is called the greatest virtue and that one should still run to Mishna. Together the two clauses seem to contradict each other; Rabbi Yoḥanan’s answer follows. -/
namespace Talmud.CourseOfLawSeenThroughStudy
open Catalog

def paragraph18 : List String := ["ת\"ר", "העוסקין", "במקרא", "מדה", "ואינה", "מדה", "במשנה", "מדה", "ונוטלין", "עליה", "שכר", "גמרא", "אין", "לך", "מדה", "גדולה", "מזו", "ולעולם", "הוי", "רץ", "למשנה", "יותר", "מן", "גמרא"]
def paragraph19 : List String := ["הא", "גופא", "קשיא", "אמרת", "בגמרא", "אין", "לך", "מדה", "גדולה", "מזו", "והדר", "אמרת", "ולעולם", "הוי", "רץ", "למשנה", "יותר", "מן", "הגמרא", "אמר", "רבי", "יוחנן"]

def words : List String := paragraph18 ++ paragraph19
abbrev rewardedStudy (mishna talmud : Bool) : Bool := mishna || talmud
abbrev selfContradiction (talmudGreatest runToMishna : Bool) : Bool := talmudGreatest && runToMishna

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 44).take 2 = ["רבי", "יוחנן"]) else
  false

theorem textualCase (m t : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 6).take 5 = ["במשנה", "מדה", "ונוטלין", "עליה", "שכר"]) ∧
    (rewardedStudy m t = true ↔ m = true ∨ t = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases t <;> decide

theorem consequence (g r : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 29).take 11 = ["אין", "לך", "מדה", "גדולה", "מזו", "והדר", "אמרת", "ולעולם", "הוי", "רץ", "למשנה"]) ∧
    (selfContradiction g r = true ↔ g = true ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases r <;> decide

end Talmud.CourseOfLawSeenThroughStudy
