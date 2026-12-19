import VerifiedTalmud.Catalog
/-! 81a:22. Rav Pappa. Yes. -/
namespace Talmud.RavPappaSaid
open Catalog

def words : List String := ["רב", "פפא", "אמר"]

abbrev speaker3514 : String := "Rav Pappa"

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 0).take 2 = ["רב", "פפא"]) else
  false

theorem textualCase  :
    (inPassage «rav-pappa» = true ∧
     (words.drop 0).take 2 = ["רב", "פפא"]) ∧
    (speaker3514 = "Rav Pappa") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-pappa» = true ∧
     (words.drop 2).take 1 = ["אמר"]) ∧
    (speaker3514 = "Rav Pappa") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RavPappaSaid
