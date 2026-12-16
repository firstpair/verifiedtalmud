import VerifiedTalmud.Catalog
/-! 21a:5. The question seeks a harsh or strong connotation of the demonstrative. The pair records the proposed gloss. The argument uses similarity to the word for the mighty of the land. The two forms are distinct. -/
namespace Talmud.TheMightyOfTheLandAsLexicalEvidence
open Catalog

def words : List String := ["ומאי", "משמע", "דהאל", "לישנא", "דקשה", "הוא", "דכתיב", "(יחזקאל", "יז,", "יג)", "ואת", "אילי", "הארץ", "לקח"]

abbrev comparison488 := [("האל","harsh"),("אילי","mighty")]

def inPassage (p : Person) : Bool :=
  if p = «ezekiel» then decide ((words.drop 7).take 1 = ["(יחזקאל"]) else
  false

theorem textualCase  :
    (inPassage «ezekiel» = true ∧
     (words.drop 0).take 6 = ["ומאי", "משמע", "דהאל", "לישנא", "דקשה", "הוא"]) ∧
    (comparison488.head? = some ("האל","harsh")) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «ezekiel» = true ∧
     (words.drop 10).take 4 = ["ואת", "אילי", "הארץ", "לקח"]) ∧
    (comparison488[1]? = some ("אילי","mighty") ∧ (comparison488.map Prod.fst).eraseDups.length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheMightyOfTheLandAsLexicalEvidence
