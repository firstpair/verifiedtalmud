import VerifiedTalmud.Catalog
/-! 14b:10–12. Compare the explicit provision for limbs with a test based solely on necessity for atonement. Limit the comparison to the two conveyances. Treat the inference as a proposal in the debate. -/
namespace Talmud.ExplicitAndInferredPriestlyService
open Catalog

def paragraph10 : List String := ["והרי", "הולכת", "אברים", "לכבש", "דעבודה", "שאפשר", "לבטלה", "היא", "ופסולה", "בזר", "דכתי'", "(ויקרא", "א,", "יג)", "והקרי'", "הכהן", "את", "הכל", "[והקטיר]", "המזבחה", "ואמר", "מר", "זו", "הולכת", "אברים", "לכבש"]
def paragraph11 : List String := ["היכא", "דגלי", "גלי", "והיכא", "דלא", "גלי", "לא", "גלי"]
def paragraph12 : List String := ["ולאו", "כל", "דכן", "הוא", "ומה", "הולכת", "אברים", "לכבש", "דלא", "מעכבא", "כפרה", "בעיא", "כהונה", "הולכת", "דם", "דמעכבא", "כפרה", "[לא", "כ\"ש]", "(מיבעיא)"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev explicitOnly (limbs : Bool) := limbs
abbrev strengthened (limbs necessary : Bool) := explicitOnly limbs || necessary

theorem textualCase (necessary : Bool) :
    ((words.drop 1).take 9 = ["הולכת", "אברים", "לכבש", "דעבודה", "שאפשר", "לבטלה", "היא", "ופסולה", "בזר"] ∧
     (words.drop 26).take 3 = ["היכא", "דגלי", "גלי"]) ∧
    (explicitOnly true ≠ necessary ↔ necessary = false) := by
  refine ⟨by decide, ?_⟩
  cases necessary <;> decide

theorem consequence (l n : Bool) :
    ((words.drop 39).take 8 = ["הולכת", "אברים", "לכבש", "דלא", "מעכבא", "כפרה", "בעיא", "כהונה"] ∧
     (words.drop 47).take 4 = ["הולכת", "דם", "דמעכבא", "כפרה"]) ∧
    (strengthened l n ≠ explicitOnly l ↔ l = false ∧ n = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases n <;> decide

end Talmud.ExplicitAndInferredPriestlyService
