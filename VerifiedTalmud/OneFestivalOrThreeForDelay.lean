import VerifiedTalmud.Catalog
/-! 4b:6–7. For a positive commandment only; they hold the prohibition is violated only after three festivals. Once Scripture said to bring it and he did not, he stands in violation of the prohibition at once. -/
namespace Talmud.OneFestivalOrThreeForDelay
open Catalog

def paragraph6 : List String := ["ורבנן", "ההוא", "לעשה"]
def paragraph7 : List String := ["ורבי", "מאיר", "כיון", "דאמר", "ליה", "רחמנא", "אייתי", "ולא", "אייתי", "ממילא", "קם", "ליה", "בבל", "תאחר"]

def words : List String := paragraph6 ++ paragraph7
abbrev violatesDelay (festivalsPassed : Nat) (meirView : Bool) : Bool := if meirView then decide (festivalsPassed ≥ 1) else decide (festivalsPassed ≥ 3)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 4).take 1 = ["מאיר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 0).take 3 = ["ורבנן", "ההוא", "לעשה"]) ∧
    (violatesDelay 1 false = false ∧ violatesDelay 3 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 12).take 5 = ["ממילא", "קם", "ליה", "בבל", "תאחר"]) ∧
    (violatesDelay 1 true = true ∧ violatesDelay 0 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OneFestivalOrThreeForDelay
