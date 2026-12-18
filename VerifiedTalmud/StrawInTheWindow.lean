import VerifiedTalmud.Catalog
/-! 19b:10–11. The flag says whether it is fit for animals. Rotted straw, unfit for animals, so it is a barrier. -/
namespace Talmud.StrawInTheWindow
open Catalog

def paragraph10 : List String := ["מיתיבי", "קופה", "מלאה", "תבן", "וחבית", "מלאה", "גרוגרות", "המונחים", "בחלון", "רואין", "כל", "שאילו", "ינטלו", "ויכולין", "תבן", "וגרוגרות", "לעמוד", "בפני", "עצמן", "חוצצין", "ואם", "לאו", "אין", "חוצצין", "והא", "תבן", "חזי", "לבהמתו"]
def paragraph11 : List String := ["בסריא", "חזי", "לטינא", "דאית", "ביה", "קוצי", "חזי", "להסקה", "במתונא", "חזי", "להסק", "גדול", "הסק", "גדול", "לא", "שכיח"]

def words : List String := paragraph10 ++ paragraph11
abbrev barrier2299 (fitForAnimals : Bool) := !fitForAnimals

theorem textualCase  :
    ((words.drop 24).take 4 = ["והא", "תבן", "חזי", "לבהמתו"]) ∧
    (barrier2299 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 28).take 1 = ["בסריא"]) ∧
    (barrier2299 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.StrawInTheWindow
