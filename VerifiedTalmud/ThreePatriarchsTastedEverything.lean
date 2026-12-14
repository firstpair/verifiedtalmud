import VerifiedTalmud.Catalog
/-! 17a:1. The three patriarchs, Abraham first. Each patriarch has his own verse: “with everything”, “from everything”, “everything”. -/
namespace Talmud.ThreePatriarchsTastedEverything
open Catalog

def words : List String := ["מעין", "העולם", "הבא", "אלו", "הן", "אברהם", "יצחק", "ויעקב", "אברהם", "דכתיב", "ביה", "(בראשית", "כד,", "א)", "בכל", "יצחק", "דכתיב", "ביה", "(בראשית", "כז,", "לג)", "מכל", "יעקב", "דכתיב", "ביה", "(בראשית", "לג,", "יא)", "כל"]

abbrev tasters : List Person := [«abraham», «isaac», «jacob»]
abbrev everythingWords : List String := ["בכל", "מכל", "כל"]

def inPassage (p : Person) : Bool :=
  if p = «abraham» then decide ((words.drop 5).take 1 = ["אברהם"]) else
  if p = «isaac» then decide ((words.drop 6).take 1 = ["יצחק"]) else
  if p = «jacob» then decide ((words.drop 7).take 1 = ["ויעקב"]) else
  false

theorem textualCase  :
    (inPassage «abraham» = true ∧
     inPassage «isaac» = true ∧
     inPassage «jacob» = true ∧
     (words.drop 3).take 5 = ["אלו", "הן", "אברהם", "יצחק", "ויעקב"]) ∧
    (tasters.length = 3 ∧ tasters.head? = some «abraham») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «abraham» = true ∧
     inPassage «isaac» = true ∧
     inPassage «jacob» = true ∧
     (words.drop 22).take 3 = ["יעקב", "דכתיב", "ביה"]) ∧
    (everythingWords.length = tasters.length) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreePatriarchsTastedEverything
