import VerifiedTalmud.Catalog
/-! 40a:3–5. Voted. Picking. -/
namespace Talmud.EtrogFollowsPicking
open Catalog

def paragraph3 : List String := ["שביעית", "מאן", "דכר", "שמיה", "חסורי", "מיחסרא", "והכי", "קתני", "אתרוג", "אחר", "לקיטה", "למעשר", "ואחר", "חנטה", "לשביעית", "ורבותינו", "נמנו", "באושא", "ואמרו", "אתרוג", "בתר", "לקיטה", "בין", "למעשר", "בין", "לשביעית"]
def paragraph4 : List String := ["טעמא", "דלולב", "בר", "ששית", "הנכנס", "לשביעית", "הוא", "הא", "דשביעית", "קדוש", "אמאי", "עצים", "בעלמא", "הוא", "ועצים", "אין", "בהן", "משום", "קדושת", "שביעית", "(דתנן)", "עלי", "קנים", "ועלי", "גפנים", "שגבבן", "לחובה", "על", "פני", "השדה", "לקטן", "לאכילה", "יש", "בהן", "משום", "קדוש'", "שביעית", "לקטן", "לעצים", "אין", "בהן", "משום", "קדושת", "שביעית"]
def paragraph5 : List String := ["שאני", "התם", "דאמר", "קרא", "(ויקרא", "כה,", "ו)", "לכם", "לאכלה", "לכם", "דומיא", "דלאכלה", "מי", "שהנאתו", "וביעורו", "שוה", "יצאו", "עצים", "שהנאתן", "אחר", "ביעורן"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev picking5587 : Bool := true

theorem textualCase  :
    ((words.drop 15).take 3 = ["ורבותינו", "נמנו", "באושא"]) ∧
    (picking5587 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 19).take 7 = ["אתרוג", "בתר", "לקיטה", "בין", "למעשר", "בין", "לשביעית"]) ∧
    (picking5587 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EtrogFollowsPicking
