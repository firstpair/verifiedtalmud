import VerifiedTalmud.Catalog
/-! 68b:12–13. Record service linen and the High Priest’s own white robe in order. Exactly one is chosen. Mark the Numbers passage true. The two earlier Leviticus readings use the scroll and the last is recited orally. -/
namespace Talmud.ReadingInLinenOrAPrivateRobe
open Catalog

def paragraph12 : List String := ["מתני׳", "בא", "לו", "כהן", "גדול", "לקרות", "אם", "רצה", "לקרות", "בבגדי", "בוץ", "קורא", "ואם", "לאו", "קורא", "באצטלית", "לבן", "משלו"]
def paragraph13 : List String := ["חזן", "הכנסת", "נוטל", "ספר", "תורה", "ונותנו", "לראש", "הכנסת", "וראש", "הכנסת", "נותנו", "לסגן", "והסגן", "נותנו", "לכהן", "גדול", "וכהן", "גדול", "עומד", "ומקבל", "וקורא", "אחרי", "מות", "ואך", "בעשור", "וגולל", "ספר", "תורה", "ומניחו", "בחיקו", "ואומר", "יותר", "ממה", "שקראתי", "לפניכם", "כתוב", "כאן", "(במדבר", "כט,", "ז)", "ובעשור", "שבחומש", "הפקודים", "קורא", "על", "פה"]

def words : List String := paragraph12 ++ paragraph13
abbrev reading (linen : Bool) := (linen,!linen)
abbrev scroll (numbers : Bool) := !numbers

theorem textualCase (l : Bool) :
    ((words.drop 6).take 12 = ["אם", "רצה", "לקרות", "בבגדי", "בוץ", "קורא", "ואם", "לאו", "קורא", "באצטלית", "לבן", "משלו"]) ∧
    ((reading l).1 ≠ (reading l).2) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence  :
    ((words.drop 38).take 8 = ["וקורא", "אחרי", "מות", "ואך", "בעשור", "וגולל", "ספר", "תורה"] ∧
     (words.drop 58).take 6 = ["ובעשור", "שבחומש", "הפקודים", "קורא", "על", "פה"]) ∧
    ([scroll false,scroll false,scroll true] = [true,true,false]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ReadingInLinenOrAPrivateRobe
