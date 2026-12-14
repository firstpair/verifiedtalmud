import VerifiedTalmud.Catalog
/-! 24b:11–12. The flag records that the source case is forbidden. The analogy gives the same status to meat in milk. Benefit from fruit of the first three years is forbidden without any transgression, which is the base of the argument. -/
namespace Talmud.MeatInMilkBenefit
open Catalog

def paragraph11 : List String := ["מיתיבי", "איסי", "בן", "יהודה", "אומר", "מנין", "לבשר", "בחלב", "שהוא", "אסור", "נאמר", "כאן", "(דברים", "יד,", "ב)", "כי", "עם", "קדוש", "אתה", "ונאמר", "להלן", "(שמות", "כב,", "ל)", "ואנשי", "קדש", "תהיון", "לי", "מה", "להלן", "אסור", "אף", "כאן", "אסור"]
def paragraph12 : List String := ["ואין", "לי", "אלא", "באכילה", "בהנאה", "מנין", "אמרת", "ק\"ו", "ומה", "ערלה", "שלא", "נעבדה", "בה", "עבירה", "אסורה", "בהנאה", "בשר", "בחלב", "שנעבדה", "בו", "עבירה", "אינו", "דין", "שיהא", "אסור", "בהנאה"]

def words : List String := paragraph11 ++ paragraph12
abbrev benefitForbidden (transgression : Bool) (base : Bool) := base || transgression

def inPassage (p : Person) : Bool :=
  if p = «issi-b-yehudah» then decide ((words.drop 1).take 3 = ["איסי", "בן", "יהודה"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «issi-b-yehudah» = true ∧
     (words.drop 28).take 6 = ["מה", "להלן", "אסור", "אף", "כאן", "אסור"]) ∧
    ((fun (source : Bool) => source) s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (t : Bool) :
    (inPassage «issi-b-yehudah» = true ∧
     (words.drop 42).take 8 = ["ומה", "ערלה", "שלא", "נעבדה", "בה", "עבירה", "אסורה", "בהנאה"]) ∧
    (benefitForbidden t true = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.MeatInMilkBenefit
