import VerifiedTalmud.Catalog
/-! 54a:16–18. Read the name as Eliezer following the parenthetical reading. The garden bed represents humility and the fragrance represents benefit to others. Treat these as distinct homiletic tests of endurance. Stone represents diligence. No equivalence of the underlying traits is assumed. -/
namespace Talmud.TwoImagesForEnduringStudy
open Catalog

def paragraph16 : List String := ["(סימן", "ענקים", "לחייו", "לוחות", "חרות):", "א\"ר", "(אליעזר)", "מאי", "דכתיב", "(משלי", "א,", "ט)", "וענקים", "לגרגרותיך", "אם", "משים", "אדם", "עצמו", "כענק", "זה", "שרף", "על", "הצואר", "ונראה", "ואינו", "נראה", "תלמודו", "מתקיים", "בידו", "ואם", "לאו", "אין", "תלמודו", "מתקיים", "בידו"]
def paragraph17 : List String := ["ואמר", "ר\"א", "מאי", "דכתיב", "(שיר", "השירים", "ה,", "יג)", "לחיו", "כערוגת", "הבשם", "אם", "משים", "אדם", "עצמו", "כערוגה", "זו", "שהכל", "דשין", "בה", "וכבושם", "זה", "שהכל", "מתבשמין", "בה", "תלמודו", "מתקיים", "ואם", "לאו", "אין", "תלמודו", "מתקיים"]
def paragraph18 : List String := ["וא\"ר", "מ\"ד", "(שמות", "לא,", "יח)", "לוחות", "אבן", "אם", "אדם", "משים", "עצמו", "את", "לחייו", "כאבן", "זו", "שאינה", "נמחית", "תלמודו", "מתקיים", "בידו", "ואם", "לאו", "אין", "תלמודו", "מתקיים", "בידו"]

def words : List String := paragraph16 ++ paragraph17 ++ paragraph18
abbrev spiceBed (humble benefitsOthers : Bool) := humble && benefitsOthers
abbrev stone (diligent : Bool) := diligent

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 6).take 1 = ["(אליעזר)"]) else
  false

theorem textualCase (h b : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 50).take 10 = ["כערוגה", "זו", "שהכל", "דשין", "בה", "וכבושם", "זה", "שהכל", "מתבשמין", "בה"]) ∧
    (spiceBed h b = true ↔ h = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases b <;> decide

theorem consequence (h b d : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 80).take 13 = ["כאבן", "זו", "שאינה", "נמחית", "תלמודו", "מתקיים", "בידו", "ואם", "לאו", "אין", "תלמודו", "מתקיים", "בידו"]) ∧
    (spiceBed h b = stone d ↔ d = (h && b)) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases b <;> cases d <;> decide

end Talmud.TwoImagesForEnduringStudy
