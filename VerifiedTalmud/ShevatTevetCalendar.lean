import VerifiedTalmud.Catalog
/-! 7a:8. Compare the month positions in one annual cycle, not the dates of the two historical events. Use the two ordinal numbers in the citations without wrapping to a new year. -/
namespace Talmud.ShevatTevetCalendar
open Catalog

def words : List String := ["אלא", "אמר", "רבינא", "דבר", "זה", "מתורת", "משה", "רבינו", "לא", "למדנו", "מדברי", "קבלה", "למדנו", "(זכריה", "א,", "ז)", "ביום", "עשרים", "וארבעה", "לעשתי", "עשר", "חדש", "הוא", "חדש", "שבט", "רבה", "בר", "עולא", "אמר", "מהכא", "(אסתר", "ב,", "טז)", "ותלקח", "אסתר", "אל", "המלך", "אחשורוש", "אל", "בית", "מלכותו", "בחדש", "העשירי", "הוא", "חדש", "טבת"]

def inPassage (p : Person) : Bool :=
  if p = «moses» then decide ((words.drop 6).take 1 = ["משה"]) else
  if p = «esther» then decide ((words.drop 34).take 1 = ["אסתר"]) else
  if p = «ahasuerus» then decide ((words.drop 37).take 1 = ["אחשורוש"]) else
  false

theorem textualCase (tevet shevat : Nat) :
    (inPassage «moses» = true ∧
     inPassage «esther» = true ∧
     inPassage «ahasuerus» = true ∧
     (words.drop 19).take 6 = ["לעשתי", "עשר", "חדש", "הוא", "חדש", "שבט"] ∧
     (words.drop 41).take 5 = ["בחדש", "העשירי", "הוא", "חדש", "טבת"]) ∧
    (tevet = 10 → shevat = 11 → shevat = tevet+1) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (m : Nat) :
    (inPassage «moses» = true ∧
     inPassage «esther» = true ∧
     inPassage «ahasuerus» = true ∧
     (words.drop 33).take 5 = ["ותלקח", "אסתר", "אל", "המלך", "אחשורוש"]) ∧
    (¬ (10 < m ∧ m < 11)) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ShevatTevetCalendar
