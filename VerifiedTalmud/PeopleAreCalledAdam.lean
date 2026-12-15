import VerifiedTalmud.Catalog
/-! 6b:20–21. “You are adam”: you are called adam and gentiles are not, so the verse “upon the flesh of adam” excludes them. The first flag marks Israel, the second a verse that only excludes animals. “And the persons (adam) were sixteen thousand”: there adam only excludes animals, so it does not show gentiles are called adam. -/
namespace Talmud.PeopleAreCalledAdam
open Catalog

def paragraph20 : List String := ["לאיי", "דכתיב", "(יחזקאל", "לד,", "לא)", "ואתן", "צאני", "צאן", "מרעיתי", "אדם", "אתם", "אתם", "קרויין", "אדם", "ואין", "העובדי", "כוכבים", "קרויין", "אדם"]
def paragraph21 : List String := ["והכתיב", "(במדבר", "לא,", "מו)", "ונפש", "אדם", "ששה", "עשר", "אלף", "א\"ל", "ההוא", "לאפוקי", "בהמה"]

def words : List String := paragraph20 ++ paragraph21
abbrev calledAdam (israel : Bool) (excludesAnimals : Bool) : Bool := israel || excludesAnimals
abbrev midianCaptives : Nat := 16000

theorem textualCase (e : Bool) :
    ((words.drop 11).take 8 = ["אתם", "קרויין", "אדם", "ואין", "העובדי", "כוכבים", "קרויין", "אדם"]) ∧
    (calledAdam true e = true ∧ calledAdam false false = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence  :
    ((words.drop 23).take 5 = ["ונפש", "אדם", "ששה", "עשר", "אלף"]) ∧
    (midianCaptives = 16000 ∧ calledAdam false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PeopleAreCalledAdam
