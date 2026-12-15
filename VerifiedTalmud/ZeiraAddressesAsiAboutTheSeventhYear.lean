import VerifiedTalmud.Catalog
/-! 12b:13. The prefix on the title before Asi marks the recipient. No further lineage is supplied. All words following the initial speech formula belong to the two names. The question follows on 13a. -/
namespace Talmud.ZeiraAddressesAsiAboutTheSeventhYear
open Catalog

def words : List String := ["אמר", "ליה", "ר'", "זירא", "לרב", "אסי"]

abbrev speaker := (words.drop 2).take 2
abbrev addressed := words.drop 4
abbrev afterFormula := words.drop 2

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 2).take 2 = ["ר'", "זירא"]) else
  false

theorem textualCase  :
    (inPassage «rav-zera» = true ∧
     (words.drop 0).take 6 = ["אמר", "ליה", "ר'", "זירא", "לרב", "אסי"]) ∧
    (speaker = ["ר'","זירא"] ∧ addressed = ["לרב","אסי"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-zera» = true ∧
     (words.drop 4).take 2 = ["לרב", "אסי"]) ∧
    (speaker ++ addressed = afterFormula ∧ addressed.length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ZeiraAddressesAsiAboutTheSeventhYear
