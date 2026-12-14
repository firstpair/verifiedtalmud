import VerifiedTalmud.Catalog
/-! 59b:8–10. The first flag selects Rabbi Meir’s view, the second says the woman was standing, the third that a man also urinated into the basin, adding a second doubt. Reish Lakish holds that Rabbi Meir rules her impure either way. To show his strength: he deems her pure even with a single doubt. With Rabbi Meir’s view not selected, she is pure in every case. -/
namespace Talmud.MeirAndYoseOnTheDoubleDoubt
open Catalog

def paragraph8 : List String := ["כי", "אמר", "רבי", "מאיר", "בחד", "ספקא", "אבל", "בספק", "ספקא", "לא", "מטמא", "או", "דלמא", "לא", "שנא"]
def paragraph9 : List String := ["אמר", "ריש", "לקיש", "היא", "היא", "ממאי", "מדלא", "קתני", "ר'", "מאיר", "ורבי", "יוסי", "מטהרין"]
def paragraph10 : List String := ["א\"ה", "השתא", "רבי", "מאיר", "בספק", "ספקא", "מטמא", "בחד", "ספקא", "מיבעיא", "להודיעך", "כחו", "דרבי", "יוסי", "דאפילו", "בחד", "ספקא", "מטהר"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev impureFor (meirView standing doubleDoubt : Bool) := if meirView then standing else false

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 0).take 4 = ["כי", "אמר", "רבי", "מאיר"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 15).take 4 = ["אמר", "ריש", "לקיש", "היא"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 25).take 3 = ["ורבי", "יוסי", "מטהרין"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 15).take 5 = ["אמר", "ריש", "לקיש", "היא", "היא"]) ∧
    (impureFor true true d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (s d : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 42).take 4 = ["דאפילו", "בחד", "ספקא", "מטהר"]) ∧
    (impureFor false s d = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases d <;> decide

end Talmud.MeirAndYoseOnTheDoubleDoubt
