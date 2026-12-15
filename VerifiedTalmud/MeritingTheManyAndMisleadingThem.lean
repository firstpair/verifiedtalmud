import VerifiedTalmud.Catalog
/-! 87a:6. The first flag marks one who brings merit to the many, the second one who leads the many to sin. One who brings merit to the many and misleads none is kept from sin, so that he will not be in Gehenna while his students are in Eden. The flags are as before. One who leads the many to sin, without having brought them merit, is hardly given the ability to repent. -/
namespace Talmud.MeritingTheManyAndMisleadingThem
open Catalog

def words : List String := ["כל", "המזכה", "את", "הרבים", "אין", "חטא", "בא", "על", "ידו", "וכל", "המחטיא", "את", "הרבים", "כמעט", "אין", "מספיקין", "בידו", "לעשות", "תשובה", "כל", "המזכה", "את", "הרבים", "אין", "חטא", "בא", "על", "ידו", "מ\"ט", "כדי", "שלא", "יהא", "הוא", "בגיהנם", "ותלמידיו", "בגן", "עדן", "שנאמר", "(תהלים", "טז,", "י)", "כי", "לא", "תעזוב", "נפשי", "לשאול", "לא", "תתן", "חסידך", "לראות", "שחת", "וכל", "המחטיא", "את", "הרבים", "אין", "מספיקין", "בידו", "לעשות", "תשובה", "שלא", "יהא", "הוא", "בגן", "עדן", "ותלמידיו", "בגיהנם", "שנאמר", "(משלי", "כח,", "יז)", "אדם", "עשוק", "בדם", "נפש", "עד", "בור", "ינוס", "אל", "יתמכו", "בו"]

abbrev guarded (meritsMany misleadsMany : Bool) : Bool := meritsMany && !misleadsMany
abbrev heavenHelps (meritsMany misleadsMany : Bool) : Bool := meritsMany || !misleadsMany

theorem textualCase (m : Bool) :
    ((words.drop 0).take 9 = ["כל", "המזכה", "את", "הרבים", "אין", "חטא", "בא", "על", "ידו"]) ∧
    (guarded m false = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (m : Bool) :
    ((words.drop 9).take 10 = ["וכל", "המחטיא", "את", "הרבים", "כמעט", "אין", "מספיקין", "בידו", "לעשות", "תשובה"]) ∧
    (heavenHelps m true = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.MeritingTheManyAndMisleadingThem
