import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 15a:15. Whether the space must equal the width of the skewers or boards. The first flag says the gap is as wide as them, the second that fit roofing is placed in it. The gap must let the roofing go in and out easily, wider than the skewers. The first flag says the gap is wider, the second that the roofing goes in and out with ease. -/
namespace Talmud.SpaceToEnterAndLeave
open Catalog

def words : List String := ["אמר", "לך", "רב", "הונא", "בריה", "דרב", "יהושע", "מאי", "כמותן", "בנכנס", "ויוצא"]

abbrev fitSukka (gapAsWide roofingFits : Bool) : Bool := gapAsWide && roofingFits
abbrev enterAndLeave (gapWider eased : Bool) : Bool := gapWider && eased

def inPassage (p : Person) : Bool :=
  if p = «rav-huna-b-r-yehoshua» then decide ((words.drop 2).take 5 = ["רב", "הונא", "בריה", "דרב", "יהושע"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rav-yehoshua-father-of-rav-huna» then decide ((words.drop 4).take 3 = ["בריה", "דרב", "יהושע"]) else
  false

theorem textualCase (g : Bool) :
    (participant «rav-yehoshua-father-of-rav-huna» = true) ∧
    ((inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 7).take 2 = ["מאי", "כמותן"]) ∧
    (fitSukka true true = true ∧ fitSukka g false = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (w : Bool) :
    (participant «rav-yehoshua-father-of-rav-huna» = true) ∧
    ((inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 9).take 2 = ["בנכנס", "ויוצא"]) ∧
    (enterAndLeave true true = true ∧ enterAndLeave w false = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.SpaceToEnterAndLeave
