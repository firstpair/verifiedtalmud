import VerifiedTalmud.Catalog
/-! 4b:1–2. Distinctions 0–3; two are not precise. Both are thought alone, and thought disqualifies. -/
namespace Talmud.TwoPreciseDistinctions
open Catalog

def paragraph1 : List String := ["ואע\"ג", "דתרתי", "לאו", "דוקא", "תרתי", "מיהא", "דוקא"]
def paragraph2 : List String := ["מאי", "שנא", "שינוי", "בעלים", "דלא", "הוי", "פסולו", "בגופו", "מחשבה", "בעלמא", "שינוי", "קודש", "נמי", "מחשבה", "בעלמא", "הוא", "אלא", "כיון", "דאחשבה", "פסלה", "ה\"נ", "כיון", "דאחשבה", "פסלה"]

def words : List String := paragraph1 ++ paragraph2
abbrev precise2834 (distinction : Nat) : Bool := distinction ≥ 2

theorem textualCase  :
    ((words.drop 0).take 7 = ["ואע\"ג", "דתרתי", "לאו", "דוקא", "תרתי", "מיהא", "דוקא"]) ∧
    ((List.range 4).countP (fun d => precise2834 d) = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 23).take 8 = ["אלא", "כיון", "דאחשבה", "פסלה", "ה\"נ", "כיון", "דאחשבה", "פסלה"]) ∧
    (precise2834 0 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoPreciseDistinctions
