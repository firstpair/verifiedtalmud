import VerifiedTalmud.Catalog
/-! 19b:9–10. The two stated features are absent. The first test concerns impurity by analogy to saliva, the second susceptibility of seeds. Vary the features independently to test the reasoning alone. No claim is made that every combination occurs. -/
namespace Talmud.MeirsTwoProposalsForTheGreenFluid
open Catalog

def paragraph9 : List String := ["ורבנן", "דומיא", "דרוק", "מה", "רוק", "שמתעגל", "ויוצא", "אף", "כל", "שמתעגל", "ויוצא", "לאפוקי", "האי", "דאין", "מתעגל", "ויוצא", "אי", "הכי", "שפיר", "קאמרי", "ליה", "רבנן", "לר'", "מאיר"]
def paragraph10 : List String := ["אלא", "ה\"ק", "להו", "להוי", "כמשקה", "להכשיר", "את", "הזרעים", "ורבנן", "בעי", "(במדבר", "כג:כד)", "דם", "חללים", "וליכא", "אי", "הכי", "שפיר", "קאמרי", "ליה", "רבנן", "לר'", "מאיר"]

def words : List String := paragraph9 ++ paragraph10
abbrev passes (seedQuestion gathered lifeBlood : Bool) := if seedQuestion then lifeBlood else gathered

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 23).take 1 = ["מאיר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 11).take 5 = ["לאפוקי", "האי", "דאין", "מתעגל", "ויוצא"] ∧
     (words.drop 36).take 3 = ["דם", "חללים", "וליכא"]) ∧
    (passes false false false = false ∧ passes true false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (g l : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 27).take 5 = ["להוי", "כמשקה", "להכשיר", "את", "הזרעים"]) ∧
    (passes true g l ≠ passes false g l ↔ g ≠ l) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases l <;> decide

end Talmud.MeirsTwoProposalsForTheGreenFluid
