import VerifiedTalmud.Catalog
/-! 57b:12. The first flag marks an ornament going around the forehead from ear to ear, the second one hanging to the cheeks; 1 is a totefet, 2 sarvitin. An ornament that does not encircle from ear to ear but reaches down to the cheeks is sarvitin. -/
namespace Talmud.ForeheadBandAndCheekPieces
open Catalog

def words : List String := ["איזו", "טוטפת", "ואיזו", "סרביטין", "א\"ר", "אבהו", "טוטפת", "המוקפת", "לה", "מאזן", "לאזן", "סרביטין", "המגיעין", "לה", "עד", "לחייה"]

abbrev ornament (earToEar reachesCheeks : Bool) : Nat := if earToEar then 1 else if reachesCheeks then 2 else 0

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 5).take 1 = ["אבהו"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     (words.drop 6).take 5 = ["טוטפת", "המוקפת", "לה", "מאזן", "לאזן"]) ∧
    (ornament true c = 1) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     (words.drop 11).take 5 = ["סרביטין", "המגיעין", "לה", "עד", "לחייה"]) ∧
    (ornament false true = 2 ∧ ornament false c = (if c then 2 else 0)) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.ForeheadBandAndCheekPieces
