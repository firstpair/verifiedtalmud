import VerifiedTalmud.Catalog
/-! 24b:8–10. The number names the impure portion: 1 the lost, 2 the separated, 3 the first. The flag is Abaye’s view. On Rava’s view, when the lost portion is impure, the separated one does not join it. They are all in one container, so all join; on Abaye’s view the portion that became impure makes no difference. -/
namespace Talmud.ExtraTenthDividedAndLost
open Catalog

def paragraph8 : List String := ["אמר", "רבא", "עשרון", "שחלקו", "ואבד", "אחד", "מהן", "והפריש", "אחר", "תחתיו", "ונמצא", "הראשון", "והרי", "שלשתן", "מונחין", "בביסא", "נטמא", "אבוד", "אבוד", "וראשון", "מצטרפין", "מופרש", "אין", "מצטרף"]
def paragraph9 : List String := ["נטמא", "מופרש", "מופרש", "וראשון", "מצטרפין", "אבוד", "אין", "מצטרף", "נטמא", "ראשון", "שניהם", "מצטרפין"]
def paragraph10 : List String := ["אביי", "אמר", "אפילו", "נטמא", "אחד", "מהן", "נמי", "שניהם", "מצטרפין", "מ\"ט", "כולהו", "בני", "ביקתא", "דהדדי", "נינהו"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev joinsLost (impure : Nat) (abayeView : Bool) : Bool := abayeView || impure ≠ 1

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 3 = ["אמר", "רבא", "עשרון"]) else
  if p = «abaye» then decide ((words.drop 36).take 2 = ["אביי", "אמר"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 16).take 8 = ["נטמא", "אבוד", "אבוד", "וראשון", "מצטרפין", "מופרש", "אין", "מצטרף"]) ∧
    (joinsLost 1 false = false ∧ joinsLost 2 a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Bool) :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 46).take 5 = ["כולהו", "בני", "ביקתא", "דהדדי", "נינהו"]) ∧
    (joinsLost 1 true = true ∧ joinsLost 3 a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.ExtraTenthDividedAndLost
