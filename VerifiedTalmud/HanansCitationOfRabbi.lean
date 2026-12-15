import VerifiedTalmud.Catalog
/-! 15b:5. Read the abbreviated title with Hanan and the standalone Rabbi as Yehuda HaNasi, following the aligned text. The closing phrase introduces the mishna. No substantive ruling is supplied by this fragment. -/
namespace Talmud.HanansCitationOfRabbi
open Catalog

def words : List String := ["היכא", "איתמר", "דר'", "חנן", "אמר", "רבי", "אהא", "דתנן"]

abbrev transmitters := (words.drop 2).take 4
abbrev citationIntro := words.drop 6

def inPassage (p : Person) : Bool :=
  if p = «rebbi-hanan» then decide ((words.drop 2).take 2 = ["דר'", "חנן"]) else
  if p = «rabi» then decide ((words.drop 5).take 1 = ["רבי"]) else
  false

theorem textualCase  :
    (inPassage «rebbi-hanan» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 0).take 6 = ["היכא", "איתמר", "דר'", "חנן", "אמר", "רבי"]) ∧
    (transmitters = ["דר'","חנן","אמר","רבי"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rebbi-hanan» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 4).take 4 = ["אמר", "רבי", "אהא", "דתנן"]) ∧
    (citationIntro = ["אהא","דתנן"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HanansCitationOfRabbi
