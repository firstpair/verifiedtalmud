import VerifiedTalmud.Catalog
/-! 14a:13–15. The first flag says the day has passed, the second that only the libations are owed after the animal was offered. “On its day” teaches that once the day passes there is no liability. Their meal offerings and libations may be brought at night and the next day, so the community remains liable for them. The mishna has no named sage here. -/
namespace Talmud.CompensationForCommunalOfferings
open Catalog

def paragraph13 : List String := ["קרבנות", "יחיד", "חייבין", "באחריותן", "[כו']", "מנא", "לן"]
def paragraph14 : List String := ["דת\"ר", "(ויקרא", "כג,", "לז)", "דבר", "יום", "[ביומו]", "מלמד", "שכל", "היום", "כשר", "למוספין", "(ויקרא", "כג,", "לז)", "ביומו", "מלמד", "שאם", "עבר", "היום", "ולא", "הביאן", "אינו", "חייב", "באחריותן"]
def paragraph15 : List String := ["יכול", "לא", "יהא", "חייב", "באחריות", "נסכיהם", "ואע\"פ", "שקרב", "הזבח", "ת\"ל", "(במדבר", "כט,", "יח)", "מנחתם", "ונסכיהם", "בלילה", "מנחתם", "ונסכיהם", "למחר"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15
abbrev communalLiable (dayPassed libationsAfterAnimal : Bool) : Bool := !dayPassed || libationsAfterAnimal

theorem textualCase  :
    ((words.drop 22).take 10 = ["ביומו", "מלמד", "שאם", "עבר", "היום", "ולא", "הביאן", "אינו", "חייב", "באחריותן"]) ∧
    (communalLiable true false = false ∧ communalLiable false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 45).take 6 = ["מנחתם", "ונסכיהם", "בלילה", "מנחתם", "ונסכיהם", "למחר"]) ∧
    (communalLiable true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CompensationForCommunalOfferings
