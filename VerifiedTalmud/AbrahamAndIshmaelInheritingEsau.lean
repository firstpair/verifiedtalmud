import VerifiedTalmud.Catalog
/-! 116a:16. The first flag marks the father of the line, the second one of his own descendants. A father precedes all who descend from him. Rava answers Rami bar Ḥama from the mishna: Ishmael descends from Abraham, so Abraham inherits first. -/
namespace Talmud.AbrahamAndIshmaelInheritingEsau
open Catalog

def words : List String := ["זה", "הכלל", "כל", "הקודם", "בנחלה", "יוצאי", "ירכו", "קודמין", "והאב", "קודם", "לכל", "יוצאי", "ירכו:", "בעי", "רמי", "בר", "חמא", "אבי", "האב", "ואחי", "האב", "כגון", "אברהם", "וישמעאל", "בנכסי", "עשו", "איזה", "מהן", "קודם", "אמר", "רבא", "תא", "שמע", "האב", "קודם", "לכל", "יוצאי", "ירכו", "ורמי", "בר", "חמא"]

abbrev precedes (isFather isDescendant : Bool) : Bool := isFather && !isDescendant
abbrev firstHeir (claimant : Person) : Bool := claimant = «abraham»

def inPassage (p : Person) : Bool :=
  if p = «rami-b-hama» then decide ((words.drop 14).take 3 = ["רמי", "בר", "חמא"]) else
  if p = «rava» then decide ((words.drop 29).take 2 = ["אמר", "רבא"]) else
  if p = «abraham» then decide ((words.drop 22).take 1 = ["אברהם"]) else
  if p = «ishmael» then decide ((words.drop 23).take 1 = ["וישמעאל"]) else
  if p = «esau» then decide ((words.drop 25).take 1 = ["עשו"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rami-b-hama» = true ∧
     inPassage «rava» = true ∧
     inPassage «abraham» = true ∧
     inPassage «ishmael» = true ∧
     inPassage «esau» = true ∧
     (words.drop 8).take 4 = ["והאב", "קודם", "לכל", "יוצאי"]) ∧
    (precedes true d = true ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence  :
    (inPassage «rami-b-hama» = true ∧
     inPassage «rava» = true ∧
     inPassage «abraham» = true ∧
     inPassage «ishmael» = true ∧
     inPassage «esau» = true ∧
     (words.drop 21).take 5 = ["כגון", "אברהם", "וישמעאל", "בנכסי", "עשו"]) ∧
    (firstHeir «abraham» = true ∧ firstHeir «ishmael» = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AbrahamAndIshmaelInheritingEsau
