import VerifiedTalmud.Catalog
/-! 53b:4–5. The flags mark a vow against the ingredient, eating the dish made from it, and Rabbi Yose’s view, who permits. A vow against the dish never forbids the ingredient, whichever view is followed. -/
namespace Talmud.GritsAndPorridgeInAVow
open Catalog

def paragraph4 : List String := ["מן", "הגריסין", "אסור", "במקפה", "ורבי", "יוסי", "מתיר", "מן", "המקפה", "מותר", "בגריסין", "מן", "המקפה", "אסור", "בשום", "ור'", "יוסי", "מתיר", "מן", "השום", "מותר", "במקפה"]
def paragraph5 : List String := ["מן", "העדשים", "אסור", "באשישים", "ר'", "יוסי", "מתיר", "מן", "האשישים", "מותר", "בעדשים"]

def words : List String := paragraph4 ++ paragraph5
abbrev forbids (fromIngredient eatsDish yose : Bool) := fromIngredient && eatsDish && !yose

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 5).take 1 = ["יוסי"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 0).take 7 = ["מן", "הגריסין", "אסור", "במקפה", "ורבי", "יוסי", "מתיר"]) ∧
    (forbids true true y = true ↔ y = false) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (e y : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 29).take 4 = ["מן", "האשישים", "מותר", "בעדשים"]) ∧
    (forbids false e y = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases y <;> decide

end Talmud.GritsAndPorridgeInAVow
