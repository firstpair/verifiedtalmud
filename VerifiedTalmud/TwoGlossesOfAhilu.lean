import VerifiedTalmud.Catalog
/-! 70a:7. Compare Rabbi Elazar’s three-word gloss with the words following the next interrogative. This is a textual comparison of historical terminology. Compare the opening tokens and lengths of the two expressions. -/
namespace Talmud.TwoGlossesOfAhilu
open Catalog

def words : List String := ["מאי", "אחילו", "א\"ר", "אלעזר", "אש", "של", "עצמות", "מאי", "אש", "של", "עצמות", "אמר", "אביי", "אש", "גרמי"]

abbrev firstGloss := (words.drop 4).take 3
abbrev nextQuestion := (words.drop 8).take 3
abbrev lastGloss := words.drop 13

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 3).take 1 = ["אלעזר"]) else
  if p = «abaye» then decide ((words.drop 12).take 1 = ["אביי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 0).take 7 = ["מאי", "אחילו", "א\"ר", "אלעזר", "אש", "של", "עצמות"]) ∧
    (firstGloss = nextQuestion ∧ firstGloss.length = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 11).take 4 = ["אמר", "אביי", "אש", "גרמי"]) ∧
    (firstGloss.head? = lastGloss.head? ∧ lastGloss.length + 1 = firstGloss.length) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoGlossesOfAhilu
