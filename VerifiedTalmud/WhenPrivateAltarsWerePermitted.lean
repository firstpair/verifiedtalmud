import VerifiedTalmud.Catalog
/-! 112b:9–12. Periods are numbered: 0 before the Tabernacle, 1 the Tabernacle in the wilderness, 2 Gilgal, 3 Shiloh, 4 Nov and Gibeon, 5 Jerusalem. The altars were permitted before the Tabernacle, at Gilgal and at Nov and Gibeon. From Jerusalem on they were forbidden and never permitted again, so no period from 5 onward permits them. -/
namespace Talmud.WhenPrivateAltarsWerePermitted
open Catalog

def paragraph9 : List String := ["עד", "שלא", "הוקם", "המשכן", "היו", "הבמות", "מותרות", "ועבודה", "בבכורות", "ומשהוקם", "המשכן", "נאסרו", "הבמות", "ועבודה", "בכהנים", "קדשי", "קדשים", "נאכלין", "לפנים", "מן", "הקלעים", "וקדשים", "קלים", "בכל", "מחנה", "ישראל", "באו", "לגלגל", "הותרו", "הבמות", "קדשי", "קדשים", "נאכלין", "לפנים", "מן", "הקלעים", "וקדשים", "קלים", "בכל", "מקום"]
def paragraph10 : List String := ["באו", "לשילה", "נאסרו", "הבמות", "ולא", "היה", "שם", "תקרה", "אלא", "בית", "אבנים", "בלבד", "מלמטן", "והיריעות", "מלמעלן", "והיא", "היתה", "מנוחה", "קדשי", "קדשים", "נאכלין", "לפנים", "מן", "הקלעים", "וקדשים", "קלים", "ומעשר", "שני", "בכל", "הרואה"]
def paragraph11 : List String := ["באו", "לנוב", "וגבעון", "הותרו", "הבמות", "קדשי", "קדשים", "נאכלין", "לפנים", "מן", "הקלעים", "קדשים", "קלים", "בכל", "ערי", "ישראל"]
def paragraph12 : List String := ["באו", "לירושלים", "נאסרו", "הבמות", "ולא", "היה", "להן", "היתר", "והיא", "היתה", "נחלה", "קדשי", "קדשים", "נאכלין", "לפנים", "מן", "הקלעים", "קדשים", "קלים", "ומעשר", "שני", "לפנים", "מן", "החומה"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12
abbrev bamotPermitted (era : Nat) : Bool := era == 0 || era == 2 || era == 4

theorem textualCase  :
    ((words.drop 26).take 4 = ["באו", "לגלגל", "הותרו", "הבמות"]) ∧
    ((List.range 6).filter bamotPermitted = [0, 2, 4]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (e : Nat) :
    ((words.drop 86).take 8 = ["באו", "לירושלים", "נאסרו", "הבמות", "ולא", "היה", "להן", "היתר"]) ∧
    (bamotPermitted (e + 5) = false) := by
  refine ⟨by decide, ?_⟩
  simp [bamotPermitted] <;> omega

end Talmud.WhenPrivateAltarsWerePermitted
