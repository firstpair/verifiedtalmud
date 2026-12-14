import VerifiedTalmud.Catalog
/-! 8a:1. Record the relation given in the name itself. The attribution stops at one generation. -/
namespace Talmud.JubileeTeachingSource
open Catalog

def words : List String := ["והרי", "יובלות", "ר'", "ישמעאל", "בנו", "של", "רבי", "יוחנן", "בן", "ברוקה", "היא"]

abbrev father (p : Person) : Option Person := if p = «rabbi-yishmael-b-yohanan-b-berokah» then some «rabbi-yohanan-b-berokah» else none

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-yohanan-b-berokah» then decide ((words.drop 3).take 3 = ["ישמעאל", "בנו", "של"]) else
  if p = «rabbi-yohanan-b-berokah» then decide ((words.drop 7).take 3 = ["יוחנן", "בן", "ברוקה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yishmael-b-yohanan-b-berokah» = true ∧
     inPassage «rabbi-yohanan-b-berokah» = true ∧
     (words.drop 3).take 7 = ["ישמעאל", "בנו", "של", "רבי", "יוחנן", "בן", "ברוקה"]) ∧
    (father «rabbi-yishmael-b-yohanan-b-berokah» = some «rabbi-yohanan-b-berokah») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yishmael-b-yohanan-b-berokah» = true ∧
     inPassage «rabbi-yohanan-b-berokah» = true ∧
     (words.drop 0).take 2 = ["והרי", "יובלות"]) ∧
    (father «rabbi-yohanan-b-berokah» = none) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.JubileeTeachingSource
