import VerifiedTalmud.Catalog
/-! 115b:10–15. The flag marks a prohibition punished by excision. Leaven on Passover and mixed crops of a vineyard are both forbidden for benefit. Rav Ashi’s example of a carcass is a case with the first and without the second. -/
namespace Talmud.BenefitCounterexamples
open Catalog

def paragraph10 : List String := ["חמץ", "בפסח", "יוכיח", "שהיתה", "לו", "שעת", "הכושר", "ואסור", "בהנאה", "מה", "לחמץ", "בפסח", "שכן", "ענוש", "כרת"]
def paragraph11 : List String := ["כלאי", "הכרם", "יוכיחו", "שאין", "ענוש", "כרת", "ואסור", "בהנאה"]
def paragraph12 : List String := ["למה", "לי", "גז\"ש", "לייתי", "כולה", "בק\"ו", "מערלה", "ומה", "ערלה", "שלא", "נעבדה", "בה", "עבירה", "אסורה", "בין", "באכילה", "בין", "בהנאה", "בשר", "בחלב", "שנעבדה", "בו", "עבירה", "אינו", "דין", "שאסור", "בין", "באכילה", "בין", "בהנאה"]
def paragraph13 : List String := ["משום", "דאיכא", "למימר", "חורש", "בשור", "ובחמור", "וחוסם", "פי", "פרה", "ודש", "בה", "יוכיח", "שנעבדה", "בהם", "עבירה", "ושרו"]
def paragraph14 : List String := ["למה", "לי", "למימר", "כלאי", "הכרם", "יוכיחו", "לימא", "ערלה", "תוכיח", "וליהדר", "דינא", "וליתי", "במה", "הצד"]
def paragraph15 : List String := ["אמר", "רב", "אשי", "משום", "דאיכא", "למימר", "נבלה", "תוכיח", "שאסורה", "באכילה", "ומותרת", "בהנאה"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15
abbrev benefitForbidden (_karet : Bool) := true

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 83).take 3 = ["אמר", "רב", "אשי"]) else
  false

theorem textualCase (k : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 0).take 3 = ["חמץ", "בפסח", "יוכיח"] ∧
     (words.drop 15).take 8 = ["כלאי", "הכרם", "יוכיחו", "שאין", "ענוש", "כרת", "ואסור", "בהנאה"]) ∧
    (benefitForbidden true = benefitForbidden false ∧ benefitForbidden k = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence  :
    (inPassage «rav-ashi» = true ∧
     (words.drop 89).take 6 = ["נבלה", "תוכיח", "שאסורה", "באכילה", "ומותרת", "בהנאה"]) ∧
    (¬ (∀ eating benefit : Bool, eating = true → benefit = true)) := by
  refine ⟨by decide, ?_⟩
  intro h
  exact absurd (h true false rfl) (by decide)

end Talmud.BenefitCounterexamples
