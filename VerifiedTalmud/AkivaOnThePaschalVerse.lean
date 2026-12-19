import VerifiedTalmud.Catalog
/-! 83a:15. What does he do with the verse? Sacrifice the Paschal offering. -/
namespace Talmud.AkivaOnThePaschalVerse
open Catalog

def words : List String := ["ור'", "עקיבא", "האי", "(דברים", "טז,", "ב)", "וזבחת", "פסח"]

abbrev verse3500 : String := "sacrifice the Paschal offering"

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 0).take 2 = ["ור'", "עקיבא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 0).take 2 = ["ור'", "עקיבא"]) ∧
    (verse3500 = "sacrifice the Paschal offering") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 6).take 2 = ["וזבחת", "פסח"]) ∧
    (verse3500 = "sacrifice the Paschal offering") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AkivaOnThePaschalVerse
