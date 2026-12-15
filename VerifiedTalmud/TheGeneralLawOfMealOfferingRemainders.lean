import VerifiedTalmud.Catalog
/-! 72b:23. Specific means an express provision for that offering. Compare coverage before and after invoking the general verse. The cited rule names Aaron and his sons. Restrict the comparison to the meal offerings under discussion. -/
namespace Talmud.TheGeneralLawOfMealOfferingRemainders
open Catalog

def words : List String := ["ושיריהן", "לכהנים:", "מנלן", "דכתיבא", "כתיבא", "ודלא", "כתיבא", "כתיב", "בה", "(ויקרא", "ו,", "ז)", "וזאת", "תורת", "המנחה", "הקרב", "אותה", "בני", "אהרן", "וגו'", "והנותרת", "ממנה", "יאכלו", "אהרן", "ובניו"]

abbrev namedRecipient := «aaron»
abbrev supported (specific general : Bool) := specific || general

def inPassage (p : Person) : Bool :=
  if p = «aaron» then decide ((words.drop 23).take 1 = ["אהרן"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «aaron» = true ∧
     (words.drop 3).take 6 = ["דכתיבא", "כתיבא", "ודלא", "כתיבא", "כתיב", "בה"] ∧
     (words.drop 12).take 3 = ["וזאת", "תורת", "המנחה"]) ∧
    (supported s true ≠ supported s false ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «aaron» = true ∧
     (words.drop 20).take 5 = ["והנותרת", "ממנה", "יאכלו", "אהרן", "ובניו"]) ∧
    (namedRecipient = «aaron» ∧ supported s true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.TheGeneralLawOfMealOfferingRemainders
