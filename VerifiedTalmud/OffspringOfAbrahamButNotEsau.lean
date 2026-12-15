import VerifiedTalmud.Catalog
/-! 31a:7–8. With the vow (second flag), Jews (first flag) are forbidden to him; gentiles are permitted. The flags mark descent through Isaac and through Jacob. “In Isaac” excludes Ishmael, and “not all of Isaac” excludes Esau (catalog spelling עשיו). -/
namespace Talmud.OffspringOfAbrahamButNotEsau
open Catalog

def paragraph7 : List String := ["מתני׳", "שאיני", "נהנה", "לזרע", "אברהם", "אסור", "בישראל", "ומותר", "בנוכרים"]
def paragraph8 : List String := ["גמ׳", "והאיכא", "ישמעאל", "כי", "ביצחק", "יקרא", "לך", "זרע", "(בראשית", "כא,", "יב)", "כתיב", "והאיכא", "עשו", "ביצחק", "ולא", "כל", "יצחק"]

def words : List String := paragraph7 ++ paragraph8
abbrev forbiddenTo (israel vowedSeed : Bool) : Bool := israel && vowedSeed
abbrev seed (viaIsaac viaJacob : Bool) : Bool := viaIsaac && viaJacob

def inPassage (p : Person) : Bool :=
  if p = «abraham» then decide ((words.drop 4).take 1 = ["אברהם"]) else
  if p = «ishmael» then decide ((words.drop 11).take 1 = ["ישמעאל"]) else
  if p = «isaac» then decide ((words.drop 13).take 1 = ["ביצחק"]) else
  if p = «esau» then decide ((words.drop 22).take 1 = ["עשו"]) else
  false

theorem textualCase  :
    (inPassage «abraham» = true ∧
     inPassage «ishmael» = true ∧
     inPassage «isaac» = true ∧
     inPassage «esau» = true ∧
     (words.drop 1).take 8 = ["שאיני", "נהנה", "לזרע", "אברהם", "אסור", "בישראל", "ומותר", "בנוכרים"]) ∧
    (forbiddenTo true true = true ∧ forbiddenTo false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (i j : Bool) :
    (inPassage «abraham» = true ∧
     inPassage «ishmael» = true ∧
     inPassage «isaac» = true ∧
     inPassage «esau» = true ∧
     (words.drop 23).take 4 = ["ביצחק", "ולא", "כל", "יצחק"]) ∧
    (seed i j = true ↔ i = true ∧ j = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases j <;> decide

end Talmud.OffspringOfAbrahamButNotEsau
