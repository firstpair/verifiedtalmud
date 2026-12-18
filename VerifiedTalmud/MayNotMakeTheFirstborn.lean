import VerifiedTalmud.Catalog
/-! 130b:1–2. The flag says whether it concerns the firstborn’s portion. He may not make the beloved’s son firstborn. -/
namespace Talmud.MayNotMakeTheFirstborn
open Catalog

def paragraph1 : List String := ["מה", "תלמוד", "לומר", "(דברים", "כא,", "טז)", "לא", "יוכל", "לבכר"]
def paragraph2 : List String := ["לפי", "שנאמר", "והיה", "ביום", "הנחילו", "את", "בניו", "שיכול", "והלא", "דין", "הוא", "ומה", "פשוט", "שיפה", "כחו", "שנוטל", "בראוי", "כבמוחזק", "התורה", "נתנה", "רשות", "לאב", "להנחיל", "לכל", "מי", "שירצה", "בכור", "שהורע", "כחו", "שאינו", "נוטל", "בראוי", "כבמוחזק", "לא", "כל", "שכן", "תלמוד", "לומר", "לא", "יוכל", "לבכר"]

def words : List String := paragraph1 ++ paragraph2
abbrev mayTransfer3196 (firstborn : Bool) : Bool := !firstborn

theorem textualCase  :
    ((words.drop 0).take 3 = ["מה", "תלמוד", "לומר"]) ∧
    (mayTransfer3196 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 45).take 5 = ["תלמוד", "לומר", "לא", "יוכל", "לבכר"]) ∧
    (mayTransfer3196 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MayNotMakeTheFirstborn
