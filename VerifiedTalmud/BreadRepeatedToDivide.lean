import VerifiedTalmud.Catalog
/-! 23b:2–3. Count one for wheat bread, one for barley and one for spelt. The repetition is read as dividing the oath. One oath not to drink yields one liability however many liquids were drunk. -/
namespace Talmud.BreadRepeatedToDivide
open Catalog

def paragraph2 : List String := ["אימא", "וכן", "של", "שעורים", "וכן", "של", "כוסמין", "פת", "פת", "למה", "לי", "שמע", "מיניה", "לחלק:"]
def paragraph3 : List String := ["שבועה", "שלא", "אשתה", "ושתה", "משקין", "הרבה", "אינו", "חייב", "אלא", "אחת", "כו':", "בשלמא", "התם", "דאמרת", "מייתרא", "ליה", "פת", "פת", "לחיובא", "אלא", "הכא", "מאי", "הוה", "למימר", "דלמא", "למיפטר", "נפשיה", "ממשקין", "אחריני", "קאתי"]

def words : List String := paragraph2 ++ paragraph3


theorem textualCase (w b s : Nat) :
    ((words.drop 1).take 6 = ["וכן", "של", "שעורים", "וכן", "של", "כוסמין"]) ∧
    (w = 1 → b = 1 → s = 1 → w + b + s = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (k n : Nat) :
    ((words.drop 14).take 6 = ["שבועה", "שלא", "אשתה", "ושתה", "משקין", "הרבה"]) ∧
    (k = 1 → 1 ≤ n → k ≤ n) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.BreadRepeatedToDivide
