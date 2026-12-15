import VerifiedTalmud.Catalog
/-! 93b:9–12. Parts: 0 head, 1 neck, 2 back, 3 chest, 4 sides; the head alone qualifies. Abba Bira’a (not in the catalog), son of Rabbi Eliezer ben Yaakov (identical catalog entries, left unnamed), says not on the sides. -/
namespace Talmud.HandOnTheHeadNotTheSides
open Catalog

def paragraph9 : List String := ["על", "הראש:", "תנו", "רבנן", "ידו", "על", "הראש", "ולא", "ידו", "על", "הצואר", "ידו", "על", "הראש", "ולא", "ידו", "על", "הגביים", "ידו", "על", "הראש", "ולא", "ידו", "על", "החזה"]
def paragraph10 : List String := ["כל", "הני", "למה", "לי", "צריכי", "דאי", "כתב", "רחמנא", "חד", "למעוטי", "צואר", "דלא", "קאי", "בהדי", "ראשו", "אבל", "גבו", "דקאי", "להדי", "ראשו", "אימא", "לא", "צריכא"]
def paragraph11 : List String := ["ואי", "אשמעינן", "הני", "תרי", "משום", "דלא", "איתרבי", "לתנופה", "אבל", "חזה", "דאיתרבי", "לתנופה", "אימא", "לא", "צריכא"]
def paragraph12 : List String := ["איבעיא", "להו", "ידו", "על", "הצדדין", "מהו", "תא", "שמע", "דתניא", "אבא", "ביראה", "ברבי", "אליעזר", "בן", "יעקב", "אומר", "ידו", "על", "ראשו", "ולא", "ידו", "על", "הצדדין"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12
abbrev validPlacing (part : Nat) : Bool := part = 0

theorem textualCase  :
    ((words.drop 4).take 7 = ["ידו", "על", "הראש", "ולא", "ידו", "על", "הצואר"]) ∧
    (validPlacing 0 = true ∧ validPlacing 1 = false ∧ validPlacing 2 = false ∧ validPlacing 3 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 79).take 7 = ["ידו", "על", "ראשו", "ולא", "ידו", "על", "הצדדין"]) ∧
    (validPlacing 4 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HandOnTheHeadNotTheSides
