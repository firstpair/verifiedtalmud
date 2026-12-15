import VerifiedTalmud.Catalog
/-! 87b:5–7. Consider a child of the last husband alive at his death who subsequently dies. The first flag tracks a surviving child of the earlier union. Assume no later death. Compare having a living descendant of her own with the last husband having a living descendant. -/
namespace Talmud.HerDescendantsAndHisDescendants
open Catalog

def paragraph5 : List String := ["ונעשה", "מתים", "כחיים", "לענין", "תרומה", "מק\"ו", "ומה", "במקום", "שלא", "עשה", "ולד", "מן", "הראשון", "כולד", "מן", "השני", "לפוטרה", "מן", "הייבום", "עשה", "מתים", "כחיים", "מקום", "שעשה", "ולד", "מן", "הראשון", "כולד", "מן", "השני", "לפוסלה", "מן", "התרומה", "אינו", "דין", "שנעשה", "מתים", "כחיים", "ת\"ל", "(ויקרא", "כב,", "יג)", "וזרע", "אין", "לה", "והא", "אין", "לה"]
def paragraph6 : List String := ["ונעשה", "ולד", "מן", "הראשון", "כולד", "מן", "השני", "לענין", "יבום", "מק\"ו", "ומה", "במקום", "שלא", "עשה", "מתים", "כחיים", "לענין", "תרומה", "עשה", "ולד", "מן", "הראשון", "כולד", "מן", "השני", "מקום", "שעשה", "מתים", "כחיים", "לענין", "יבום", "אינו", "דין", "שנעשה", "ולד", "מן", "הראשון", "כולד", "מן", "השני", "ת\"ל", "(דברים", "כה,", "ה)", "ובן", "אין", "לו", "והא", "אין", "לו"]
def paragraph7 : List String := ["ולא", "נעשה", "ולד", "מן", "הראשון", "כולד", "מן", "השני", "לתרומה", "מק\"ו", "מה", "במקום", "שעשה", "מתים", "כחיים", "לפוטרה", "מן", "הייבום", "לא", "עשה", "ולד", "מן", "הראשון", "כולד", "מן", "השני", "מקום", "שלא", "עשה", "מתים", "כחיים", "לענין", "תרומה", "אינו", "דין", "שלא", "נעשה", "ולד", "מן", "הראשון", "כולד", "מן", "השני", "תלמוד", "לומר", "אין", "לה", "והא", "יש", "לה:"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev barsReturn (firstAlive secondAlive : Bool) := firstAlive || secondAlive
abbrev exempt (secondAlive laterDeath : Bool) := secondAlive || laterDeath

theorem textualCase (f : Bool) :
    ((words.drop 38).take 10 = ["ת\"ל", "(ויקרא", "כב,", "יג)", "וזרע", "אין", "לה", "והא", "אין", "לה"] ∧
     (words.drop 92).take 6 = ["ובן", "אין", "לו", "והא", "אין", "לו"]) ∧
    (exempt false true = true ∧ barsReturn f false = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f s : Bool) :
    ((words.drop 116).take 8 = ["לא", "עשה", "ולד", "מן", "הראשון", "כולד", "מן", "השני"] ∧
     (words.drop 141).take 7 = ["תלמוד", "לומר", "אין", "לה", "והא", "יש", "לה:"]) ∧
    ((barsReturn f s ≠ exempt s false) ↔ f = true ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases s <;> decide

end Talmud.HerDescendantsAndHisDescendants
