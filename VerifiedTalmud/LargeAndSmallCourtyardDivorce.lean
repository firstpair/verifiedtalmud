import VerifiedTalmud.Catalog
/-! 92b:2–3. The first flag marks the bill or leader in the small courtyard, the second the woman or congregation in the large one. With the woman in the large courtyard and the bill in the small she is divorced; reversed, she is not. With the congregation in the small courtyard and the prayer leader in the large one they do not fulfil their obligation; the reverse case they do. -/
namespace Talmud.LargeAndSmallCourtyardDivorce
open Catalog

def paragraph2 : List String := ["אשה", "בגדולה", "וגט", "בקטנה", "מתגרשת", "אשה", "בקטנה", "וגט", "בגדולה", "אינה", "מתגרשת"]
def paragraph3 : List String := ["צבור", "בגדולה", "ושליח", "צבור", "בקטנה", "יוצאין", "ידי", "חובתן", "ציבור", "בקטנה", "ושליח", "ציבור", "בגדולה", "אין", "יוצאין", "ידי", "חובתן"]

def words : List String := paragraph2 ++ paragraph3
abbrev reaches (itemInSmall personInLarge : Bool) : Bool := itemInSmall && personInLarge

theorem textualCase (s : Bool) :
    ((words.drop 0).take 5 = ["אשה", "בגדולה", "וגט", "בקטנה", "מתגרשת"]) ∧
    (reaches true true = true ∧ reaches false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (l : Bool) :
    ((words.drop 19).take 9 = ["ציבור", "בקטנה", "ושליח", "ציבור", "בגדולה", "אין", "יוצאין", "ידי", "חובתן"]) ∧
    (reaches l false = false ∧ reaches true true = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.LargeAndSmallCourtyardDivorce
