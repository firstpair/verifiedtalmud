import VerifiedTalmud.Catalog
/-! 17b:11–12. Positions are integral. Pardon intervenes before bodily healing, so the latter must be at least two places later. Both successors follow pardon. Swapping their positions preserves these particular constraints, leaving their relative order for further discussion. -/
namespace Talmud.PardonBeforeHealingAndRedemption
open Catalog

def paragraph11 : List String := ["אי", "הכי", "לימא", "רפואה", "בתרה", "דתשובה", "לא", "ס\"ד", "דכתיב", "(ישעיהו", "נה,", "ז)", "וישוב", "אל", "ה'", "וירחמהו", "ואל", "אלהינו", "כי", "ירבה", "לסלוח"]
def paragraph12 : List String := ["ומאי", "חזית", "דסמכת", "אהא", "סמוך", "אהא", "כתב", "קרא", "אחרינא", "(תהלים", "קג,", "ג)", "הסולח", "לכל", "עוניכי", "הרופא", "לכל", "תחלואיכי", "הגואל", "משחת", "חייכי", "למימרא", "דגאולה", "ורפואה", "בתר", "סליחה", "היא", "והכתיב", "ושב", "ורפא", "לו", "ההוא", "לאו", "רפואה", "דתחלואים", "היא", "אלא", "רפואה", "דסליחה", "היא"]

def words : List String := paragraph11 ++ paragraph12
abbrev sequence2008 (r p h g : Nat) := r < p ∧ p < h ∧ p < g

theorem textualCase (r p h g : Nat) :
    ((words.drop 12).take 4 = ["וישוב", "אל", "ה'", "וירחמהו"] ∧
     (words.drop 18).take 3 = ["כי", "ירבה", "לסלוח"]) ∧
    (sequence2008 r p h g → r + 2 ≤ h ∧ r + 2 ≤ g) := by
  refine ⟨by decide, ?_⟩
  unfold sequence2008
  omega

theorem consequence (r p h g : Nat) :
    ((words.drop 42).take 6 = ["למימרא", "דגאולה", "ורפואה", "בתר", "סליחה", "היא"]) ∧
    (sequence2008 r p h g ↔ sequence2008 r p g h) := by
  refine ⟨by decide, ?_⟩
  unfold sequence2008
  omega

end Talmud.PardonBeforeHealingAndRedemption
