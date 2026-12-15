import VerifiedTalmud.Catalog
/-! 17b:7. The flags mark being on the roofs and food of the most sacred order. The roofs were not sanctified, so the most sacred offerings are not eaten there (and lesser offerings not slaughtered there). The flags mark an impure person and entry in the normal way. The Torah forbids only the normal manner of entering, so entry through the roofs does not make him liable. -/
namespace Talmud.ImpureEnteringByTheRoofsIsExempt
open Catalog

def words : List String := ["תניא", "נמי", "הכי", "גגין", "הללו", "אין", "אוכלין", "שם", "קדשי", "קדשים", "ואין", "שוחטין", "שם", "קדשים", "קלים", "וטמא", "שנכנס", "דרך", "גגין", "להיכל", "פטור", "שנאמר", "(ויקרא", "יב,", "ד)", "ואל", "המקדש", "לא", "תבא", "דרך", "ביאה", "אסרה", "תורה:"]

abbrev liable (impure normalEntry : Bool) := impure && normalEntry
abbrev mayEatMostSacred (onRoof mostSacred : Bool) := !(onRoof && mostSacred)

theorem textualCase (r m : Bool) :
    ((words.drop 3).take 7 = ["גגין", "הללו", "אין", "אוכלין", "שם", "קדשי", "קדשים"]) ∧
    (mayEatMostSacred true true = false ∧ mayEatMostSacred false m = true ∧ mayEatMostSacred r false = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases m <;> decide

theorem consequence (n : Bool) :
    ((words.drop 27).take 5 = ["לא", "תבא", "דרך", "ביאה", "אסרה"]) ∧
    (liable true true = true ∧ liable true false = false ∧ liable false n = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.ImpureEnteringByTheRoofsIsExempt
