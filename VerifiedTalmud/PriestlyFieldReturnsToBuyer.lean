import VerifiedTalmud.Catalog
/-! 26b:6–7. Asked. No. -/
namespace Talmud.PriestlyFieldReturnsToBuyer
open Catalog

def paragraph6 : List String := ["והתניא", "(ויקרא", "כז,", "כד)", "ישוב", "השדה", "לאשר", "קנהו", "מאתו", "יכול", "יחזור", "לגזבר", "שלקחה", "הימנו", "ת\"ל", "(ויקרא", "כז,", "כד)", "לאשר", "לו", "אחוזת", "הארץ"]
def paragraph7 : List String := ["מה", "תלמוד", "לומר", "לאשר", "קנהו", "שדה", "שיצאה", "לכהנים", "ומכרה", "כהן", "והקדישה", "לוקח", "וגאלה", "אחר", "יכול", "תחזור", "לבעלים", "הראשונים", "ת\"ל", "לאשר", "קנהו"]

def words : List String := paragraph6 ++ paragraph7
abbrev returns5300 : Bool := false

theorem textualCase  :
    ((words.drop 9).take 5 = ["יכול", "יחזור", "לגזבר", "שלקחה", "הימנו"]) ∧
    (returns5300 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 36).take 7 = ["יכול", "תחזור", "לבעלים", "הראשונים", "ת\"ל", "לאשר", "קנהו"]) ∧
    (returns5300 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PriestlyFieldReturnsToBuyer
