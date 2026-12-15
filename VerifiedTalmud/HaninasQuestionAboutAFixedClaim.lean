import VerifiedTalmud.Catalog
/-! 50b:16. The first alternative about collecting from liened property requires both a fixed amount and writing. Use the alternative opening Gittin 51a, where a fixed amount might suffice alone. The dilemma remains open here. -/
namespace Talmud.HaninasQuestionAboutAFixedClaim
open Catalog

def words : List String := ["איבעיא", "להו", "לרבי", "חנינא", "קצובין", "וכתובין", "בעי"]

abbrev authority := «rabbi-chanina-b-chama»
abbrev qualifies (writingRequired fixedAmount written : Bool) := fixedAmount && (!writingRequired || written)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 2).take 2 = ["לרבי", "חנינא"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 0).take 7 = ["איבעיא", "להו", "לרבי", "חנינא", "קצובין", "וכתובין", "בעי"]) ∧
    (authority = «rabbi-chanina-b-chama» ∧ qualifies true false w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (f w : Bool) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 4).take 3 = ["קצובין", "וכתובין", "בעי"]) ∧
    (qualifies true f w ≠ qualifies false f w ↔ f = true ∧ w = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases w <;> decide

end Talmud.HaninasQuestionAboutAFixedClaim
