import VerifiedTalmud.Catalog
/-! 26a:10–11. No. The ancestral owner. -/
namespace Talmud.ToWhomHeBoughtIt
open Catalog

def paragraph10 : List String := ["והתניא", "(ויקרא", "כז,", "כד)", "בשנת", "היובל", "ישוב", "השדה", "לאשר", "קנהו", "מאתו", "יכול", "יחזור", "לגזבר", "שלקחו", "ממנו", "תלמוד", "לומר", "(ויקרא", "כז,", "כד)", "לאשר", "לו", "אחוזת", "הארץ"]
def paragraph11 : List String := ["יאמר", "לאשר", "לו", "אחוזת", "הארץ", "מה", "תלמוד", "לומר", "לאשר", "קנהו", "מאתו", "שדה", "שיצאת", "לכהנים", "ומכרה", "כהן", "והקדישה", "לוקח", "וגאלה", "אחר", "יכול", "תחזור", "לבעלים", "הראשונים", "ת\"ל", "לאשר", "קנהו"]

def words : List String := paragraph10 ++ paragraph11
abbrev toTreasurer4085 : Bool := false

theorem textualCase  :
    ((words.drop 11).take 5 = ["יכול", "יחזור", "לגזבר", "שלקחו", "ממנו"]) ∧
    (toTreasurer4085 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 21).take 4 = ["לאשר", "לו", "אחוזת", "הארץ"]) ∧
    (toTreasurer4085 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ToWhomHeBoughtIt
