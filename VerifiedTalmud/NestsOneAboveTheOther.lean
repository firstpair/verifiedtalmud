import VerifiedTalmud.Catalog
/-! 11a:3–4. Levels: the lower nest is 0 and the upper 1. The designated birds may have left, and undesignated ones from the upper nest may have slipped down; slipping down needs no climbing. Birds from the lower nest can reach the upper one by clinging and climbing; without climbing they could not. -/
namespace Talmud.NestsOneAboveTheOther
open Catalog

def paragraph3 : List String := ["אמר", "אביי", "בדף", "רבא", "אמר", "בשני", "קנין", "זו", "למעלה", "מזו", "עסקינן", "ולא", "מבעיא", "זמן", "בתחתונה", "ולא", "זמן", "בעליונה", "ומצא", "בתחתונה", "ולא", "מצא", "בעליונה", "דאסירן", "דאמרינן", "הנך", "אזלו", "לעלמא", "והנך", "אשתרבובי", "אשתרבוב", "ונחות"]
def paragraph4 : List String := ["אלא", "אפילו", "זמן", "בעליונה", "ולא", "זמן", "בתחתונה", "ובא", "ומצא", "בעליונה", "ולא", "מצא", "בתחתונה", "הנך", "נמי", "אסירי", "דאמרינן", "הנך", "אזלו", "לעלמא", "והנך", "סרוכי", "סריך", "וסליקו:"]

def words : List String := paragraph3 ++ paragraph4
abbrev canReach (fromLevel toLevel : Nat) (climb : Bool) : Bool := toLevel < fromLevel || (climb && fromLevel < toLevel)

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  if p = «rava» then decide ((words.drop 3).take 1 = ["רבא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 25).take 7 = ["הנך", "אזלו", "לעלמא", "והנך", "אשתרבובי", "אשתרבוב", "ונחות"]) ∧
    (canReach 1 0 c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 53).take 2 = ["סרוכי", "סריך"]) ∧
    (canReach 0 1 true = true ∧ canReach 0 1 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NestsOneAboveTheOther
