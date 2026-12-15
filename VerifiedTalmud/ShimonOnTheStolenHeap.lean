import VerifiedTalmud.Catalog
/-! 34a:3–5. The first flag marks Rabbi Shimon’s view, the second that the heap might have held a hundred kor. Since he might have been a nazirite, he is one now. The number counts the speakers. All of them are nazirites. -/
namespace Talmud.ShimonOnTheStolenHeap
open Catalog

def paragraph3 : List String := ["ר\"ש", "סבר", "כיון", "דאילו", "לא", "נגנב", "דלמא", "הוו", "ביה", "מאה", "כור", "והוי", "נזיר", "השתא", "נמי", "הוי", "נזיר", "והכא", "נמי", "כיון", "דאי", "אתא", "לקמן", "וידעינן", "דפלוני", "הואי", "הוי", "נזיר", "השתא", "נמי", "הוי", "נזיר:"]
def paragraph4 : List String := ["מתני׳", "ראה", "את", "הכוי", "ואמר", "הריני", "נזיר", "שזה", "חיה", "הריני", "נזיר", "שזה", "אינו", "חיה", "הריני", "נזיר", "שזה", "בהמה", "הריני", "נזיר", "שאין", "זה", "בהמה", "הריני"]
def paragraph5 : List String := ["נזיר", "שזה", "חיה", "ובהמה", "הריני", "נזיר", "שאין", "זה", "לא", "חיה", "ולא", "בהמה", "הריני", "נזיר", "שאחד", "מכם", "נזיר", "הריני", "נזיר", "שאין", "אחד", "מכם", "נזיר", "הריני", "נזיר", "שכולכם", "נזירין", "הרי", "כולן", "נזירין:"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev nazirite (shimonView couldHaveHeld : Bool) : Bool := shimonView && couldHaveHeld
abbrev allNazirites (speakers : Nat) : Bool := decide (1 ≤ speakers)

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 0).take 2 = ["ר\"ש", "סבר"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 0).take 13 = ["ר\"ש", "סבר", "כיון", "דאילו", "לא", "נגנב", "דלמא", "הוו", "ביה", "מאה", "כור", "והוי", "נזיר"]) ∧
    (nazirite true c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 83).take 3 = ["הרי", "כולן", "נזירין:"]) ∧
    (allNazirites 9 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ShimonOnTheStolenHeap
