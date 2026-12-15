import VerifiedTalmud.Catalog
/-! 89a:1–2. The first flag says the residents joined an eiruv, the second that they dug the pit. With a joint eiruv all may pour. Rav Ashi: it is a decree, lest one carry vessels from the houses to the courtyard; without an eiruv or one’s own pit, pouring is forbidden. -/
namespace Talmud.PouringWaterWithoutAnEiruv
open Catalog

def paragraph1 : List String := ["לא", "שנו", "אלא", "שלא", "עירבו", "אבל", "עירבו", "מותרין"]
def paragraph2 : List String := ["וכי", "לא", "עירבו", "מאי", "טעמא", "לא", "אמר", "רב", "אשי", "גזירה", "דילמא", "אתי", "לאפוקי", "ממאני", "דבתים", "להתם:"]

def words : List String := paragraph1 ++ paragraph2
abbrev mayPour (joinedEiruv dugPit : Bool) : Bool := joinedEiruv || dugPit

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 15).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 0).take 8 = ["לא", "שנו", "אלא", "שלא", "עירבו", "אבל", "עירבו", "מותרין"]) ∧
    (mayPour true d = true ∧ mayPour false d = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence  :
    (inPassage «rav-ashi» = true ∧
     (words.drop 17).take 6 = ["גזירה", "דילמא", "אתי", "לאפוקי", "ממאני", "דבתים"]) ∧
    (mayPour false false = false ∧ mayPour true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PouringWaterWithoutAnEiruv
