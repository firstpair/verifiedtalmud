import VerifiedTalmud.Catalog
/-! 45a:2. The adversative clause singles out Yannai immediately before the first statement of difficulty. The text repeats the same assessment at the end. The challenge remains open here. -/
namespace Talmud.TheRepeatedDifficultyForYannai
open Catalog

def words : List String := ["אלא", "לר'", "ינאי", "קשיא", "קשיא"]

abbrev verdict118 := words.drop 3

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yannai» then decide ((words.drop 1).take 2 = ["לר'", "ינאי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yannai» = true ∧
     (words.drop 0).take 4 = ["אלא", "לר'", "ינאי", "קשיא"]) ∧
    (words[2]? = some "ינאי" ∧ verdict118.head? = some "קשיא") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yannai» = true ∧
     (words.drop 3).take 2 = ["קשיא", "קשיא"]) ∧
    (verdict118 = List.replicate 2 "קשיא") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheRepeatedDifficultyForYannai
