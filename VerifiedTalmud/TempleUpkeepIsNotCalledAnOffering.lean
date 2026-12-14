import VerifiedTalmud.Catalog
/-! 13a:10–12. The first flag says it is an altar offering, the second that it is consecrated for Temple upkeep. What is not called an offering is excluded. Only what comes to the entrance of the Tent of Meeting brings liability for slaughter outside; upkeep property does not, so the rule applies only to an altar offering that is not upkeep property. -/
namespace Talmud.TempleUpkeepIsNotCalledAnOffering
open Catalog

def paragraph10 : List String := ["גמ׳", "ת\"ר", "יכול", "יהו", "קדשי", "בדק", "הבית", "עושין", "תמורה", "ת\"ל", "(ויקרא", "כז,", "ט)", "קרבן", "מי", "שנקראו", "קרבן", "יצאו", "קדשי", "בדק", "הבית", "שלא", "נקראו", "קרבן"]
def paragraph11 : List String := ["ולא", "והתניא", "אי", "(ויקרא", "יז,", "ד)", "קרבן", "שומע", "אני", "אפילו", "קדשי", "בדק", "הבית", "שנקראו", "קרבן", "כענין", "שנאמר", "(במדבר", "לא,", "נ)", "ונקרב", "את", "קרבן", "ה'", "וגו'"]
def paragraph12 : List String := ["ת\"ל", "(ויקרא", "יז,", "ד)", "ואל", "פתח", "אהל", "מועד", "לא", "הביאו", "כל", "הבא", "אל", "פתח", "אהל", "מועד", "חייבין", "עליו", "משום", "שחוטי", "חוץ", "וכל", "שאינו", "בא", "לפתח", "אהל", "מועד", "אין", "חייבין", "עליו", "משום", "שחוטי", "חוץ", "אלמא", "איקרו", "קרבן"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev substitutes (altarOffering templeUpkeep : Bool) : Bool := altarOffering && !templeUpkeep

theorem textualCase  :
    ((words.drop 17).take 7 = ["יצאו", "קדשי", "בדק", "הבית", "שלא", "נקראו", "קרבן"]) ∧
    (substitutes true false = true ∧ substitutes false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    ((words.drop 59).take 11 = ["כל", "הבא", "אל", "פתח", "אהל", "מועד", "חייבין", "עליו", "משום", "שחוטי", "חוץ"]) ∧
    (substitutes a b = true ↔ (a = true ∧ b = false)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.TempleUpkeepIsNotCalledAnOffering
