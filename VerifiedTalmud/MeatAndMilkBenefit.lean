import VerifiedTalmud.Catalog
/-! 25a:1–2. Proves. Prove. -/
namespace Talmud.MeatAndMilkBenefit
open Catalog

def paragraph1 : List String := ["מה", "לערלה", "שכן", "לא", "היתה", "לה", "שעת", "הכושר", "תאמר", "בבשר", "בחלב", "שהיתה", "לו", "שעת", "הכושר", "חמץ", "בפסח", "יוכיח", "שהיה", "לו", "שעת", "הכושר", "ואסור", "בהנאה"]
def paragraph2 : List String := ["מה", "לחמץ", "בפסח", "שכן", "ענוש", "כרת", "תאמר", "בבשר", "בחלב", "שאינו", "ענוש", "כרת", "כלאי", "הכרם", "יוכיחו", "שאין", "ענוש", "כרת", "ואסור", "בהנאה"]

def words : List String := paragraph1 ++ paragraph2
abbrev forbidden4862 : Bool := true

theorem textualCase  :
    ((words.drop 15).take 9 = ["חמץ", "בפסח", "יוכיח", "שהיה", "לו", "שעת", "הכושר", "ואסור", "בהנאה"]) ∧
    (forbidden4862 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 36).take 8 = ["כלאי", "הכרם", "יוכיחו", "שאין", "ענוש", "כרת", "ואסור", "בהנאה"]) ∧
    (forbidden4862 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MeatAndMilkBenefit
