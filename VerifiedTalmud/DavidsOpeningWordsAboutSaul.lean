import VerifiedTalmud.Catalog
/-! 78b:21. The reporting verb introduces David. Saul is the topic of the ensuing statement about mourning. The fragment ends with the expression for elapsed time. No duration is supplied in these last two words. -/
namespace Talmud.DavidsOpeningWordsAboutSaul
open Catalog

def words : List String := ["אמר", "דוד", "שאול", "נפקו", "להו"]

abbrev speech117 := (words[1]!,words[2]!)

def inPassage (p : Person) : Bool :=
  if p = «king-david» then decide ((words.drop 1).take 1 = ["דוד"]) else
  if p = «king-saul» then decide ((words.drop 2).take 1 = ["שאול"]) else
  false

theorem textualCase  :
    (inPassage «king-david» = true ∧
     inPassage «king-saul» = true ∧
     (words.drop 0).take 3 = ["אמר", "דוד", "שאול"]) ∧
    (speech117 = ("דוד","שאול") ∧ speech117.1 ≠ speech117.2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «king-david» = true ∧
     inPassage «king-saul» = true ∧
     (words.drop 2).take 3 = ["שאול", "נפקו", "להו"]) ∧
    (words.drop 3 = ["נפקו","להו"] ∧ words.length = 5) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DavidsOpeningWordsAboutSaul
