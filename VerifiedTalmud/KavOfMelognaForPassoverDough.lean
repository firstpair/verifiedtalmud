import VerifiedTalmud.Catalog
/-! 48a:18. Rav: a kav of Melogna; more risks leavening. The first flag says the dough reaches a kav, the second that it is dough. The same kav is the minimum for ḥalla. -/
namespace Talmud.KavOfMelognaForPassoverDough
open Catalog

def words : List String := ["אמר", "רב", "קבא", "מלוגנאה", "לפיסחא", "וכן", "לחלה", "(והתניא)"]

abbrev doughAllowed (kavs : Nat) : Bool := decide (kavs ≤ 1)
abbrev hallaDue (aKav isDough : Bool) : Bool := aKav && isDough

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 1).take 1 = ["רב"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     (words.drop 2).take 3 = ["קבא", "מלוגנאה", "לפיסחא"]) ∧
    (doughAllowed 1 = true ∧ doughAllowed 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (k : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 5).take 2 = ["וכן", "לחלה"]) ∧
    (hallaDue k true = k) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.KavOfMelognaForPassoverDough
