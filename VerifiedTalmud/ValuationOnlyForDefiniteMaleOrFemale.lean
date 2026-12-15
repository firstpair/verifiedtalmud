import VerifiedTalmud.Catalog
/-! 28b:17–18. The flags mark a definite male and a definite female. Leviticus 27 sets fifty shekels for the male and thirty for the female. A tumtum or hermaphrodite is neither a definite male nor a definite female, so no valuation applies. -/
namespace Talmud.ValuationOnlyForDefiniteMaleOrFemale
open Catalog

def paragraph17 : List String := ["וכל", "היכא", "דכתיב", "מזכר", "עד", "נקבה", "למעוטי", "טומטום", "ואנדרוגינוס", "הוא", "דאתא", "והא", "גבי", "ערכין", "דכתיב", "(ויקרא", "כז", ")", "הזכר"]
def paragraph18 : List String := ["ותניא", "הזכר", "ולא", "טומטום", "ואנדרוגינוס", "יכול", "לא", "יהא", "בערך", "איש", "אבל", "יהא", "בערך", "אשה", "תלמוד", "לומר", "הזכר", "ואם", "נקבה", "זכר", "ודאי", "נקבה", "ודאית", "ולא", "טומטום", "ואנדרוגינוס"]

def words : List String := paragraph17 ++ paragraph18
abbrev valuation (male female : Bool) : Nat := if male && !female then 50 else if female && !male then 30 else 0

theorem textualCase (s : Nat) :
    ((words.drop 11).take 4 = ["והא", "גבי", "ערכין", "דכתיב"]) ∧
    (s = 50 → valuation true false = s ∧ valuation false true = 30) := by
  refine ⟨by decide, ?_⟩
  intro h
  subst h
  decide

theorem consequence (b : Bool) :
    ((words.drop 38).take 7 = ["זכר", "ודאי", "נקבה", "ודאית", "ולא", "טומטום", "ואנדרוגינוס"]) ∧
    (valuation b b = 0) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.ValuationOnlyForDefiniteMaleOrFemale
