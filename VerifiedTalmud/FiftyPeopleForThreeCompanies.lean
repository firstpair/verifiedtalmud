import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 64b:3–4. Start with thirty participants and replace ten at each of two handovers. To retain thirty after each exchange of this size, precisely ten must leave at each handover. Fifty distinct participants suffice when the arrivals are new. Of the thirty original participants, ten leave at the first handover. Even if every departure at the second is also an original participant, at least ten of the original thirty remain. The bound is attained exactly when none of the first replacements leaves. -/
namespace Talmud.FiftyPeopleForThreeCompanies
open Catalog

def paragraph3 : List String := ["גמ׳", "א\"ר", "יצחק", "אין", "הפסח", "נשחט", "אלא", "בג'", "כתות", "של", "שלשים", "שלשים", "בני", "אדם", "מ\"ט", "קהל", "ועדה", "וישראל", "מספקא", "לן", "אי", "בבת", "אחת", "אי", "בזה", "אחר", "זה"]
def paragraph4 : List String := ["הלכך", "בעינן", "שלש", "כתות", "של", "שלשים", "שלשים", "בני", "אדם", "דאי", "בבת", "אחת", "הא", "איכא", "ואי", "בזה", "אחר", "זה", "הא", "איכא", "הלכך", "בחמשין", "נמי", "סגיא", "דעיילי", "תלתין", "ועבדי", "עיילי", "עשרה", "ונפקי", "עשרה", "עיילי", "עשרה", "ונפקי", "עשרה:"]

def words : List String := paragraph3 ++ paragraph4
def nextSize (current enters leaves : Nat) := current + enters - leaves


def participant (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((paragraph3.drop 1).take 2 = ["א\"ר", "יצחק"]) else
  false

theorem textualCase (a b : Nat) :
    (participant «rabbi-yitzhak» = true) ∧
    (((words.drop 29).take 7 = ["שלש", "כתות", "של", "שלשים", "שלשים", "בני", "אדם"] ∧
     (words.drop 51).take 3 = ["דעיילי", "תלתין", "ועבדי"] ∧
     (words.drop 58).take 4 = ["עיילי", "עשרה", "ונפקי", "עשרה:"]) ∧
    ((nextSize 30 10 a = 30 ∧ nextSize (nextSize 30 10 a) 10 b = 30) ↔ a = 10 ∧ b = 10 ∧ 30+10+10 = 50)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold nextSize
  omega

theorem consequence (original newcomers : Nat) :
    (participant «rabbi-yitzhak» = true) ∧
    (((words.drop 47).take 4 = ["הלכך", "בחמשין", "נמי", "סגיא"] ∧
     (words.drop 54).take 8 = ["עיילי", "עשרה", "ונפקי", "עשרה", "עיילי", "עשרה", "ונפקי", "עשרה:"]) ∧
    (original + newcomers = 10 → 10 ≤ 30 - 10 - original ∧ (30 - 10 - original = 10 ↔ newcomers = 0))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

end Talmud.FiftyPeopleForThreeCompanies
