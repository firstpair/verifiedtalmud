import VerifiedTalmud.Catalog
/-! 16a:16. Record the son named with his father in the phrase. The phrase names Isaac as son of Abraham. -/
namespace Talmud.RamHornBinding
open Catalog

def words : List String := ["אמר", "רבי", "אבהו", "למה", "תוקעין", "בשופר", "של", "איל", "אמר", "הקדוש", "ברוך", "הוא", "תקעו", "לפני", "בשופר", "של", "איל", "כדי", "שאזכור", "לכם", "עקידת", "יצחק", "בן", "אברהם", "ומעלה", "אני", "עליכם", "כאילו", "עקדתם", "עצמכם", "לפני"]

abbrev boundSon (p : Person) : Option Person := if p = «abraham» then some «isaac» else none

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 2).take 1 = ["אבהו"]) else
  if p = «isaac» then decide ((words.drop 21).take 1 = ["יצחק"]) else
  if p = «abraham» then decide ((words.drop 23).take 1 = ["אברהם"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «isaac» = true ∧
     inPassage «abraham» = true ∧
     (words.drop 20).take 4 = ["עקידת", "יצחק", "בן", "אברהם"]) ∧
    (boundSon «abraham» = some «isaac») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «isaac» = true ∧
     inPassage «abraham» = true ∧
     (words.drop 12).take 5 = ["תקעו", "לפני", "בשופר", "של", "איל"]) ∧
    (boundSon «isaac» = none ∧ boundSon «abraham» ≠ boundSon «isaac») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RamHornBinding
