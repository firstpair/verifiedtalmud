import VerifiedTalmud.Catalog
/-! 121a:14. Preserve the complete locative qualification after the speaker’s name. Use the two features of the gloss to distinguish the base from the hard material. -/
namespace Talmud.TheHornRegionInRavPappasGloss
open Catalog

def words : List String := ["קרנים", "אמר", "רב", "פפא", "במקום", "שחותכין", "ויוצא", "מהן", "דם:"]

abbrev region := words.drop 4
abbrev included (atCut blood : Bool) := atCut && blood

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 2).take 2 = ["רב", "פפא"]) else
  false

theorem textualCase  :
    (inPassage «rav-pappa» = true ∧
     (words.drop 0).take 4 = ["קרנים", "אמר", "רב", "פפא"] ∧
     (words.drop 4).take 5 = ["במקום", "שחותכין", "ויוצא", "מהן", "דם:"]) ∧
    (region = ["במקום","שחותכין","ויוצא","מהן","דם:"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 4).take 5 = ["במקום", "שחותכין", "ויוצא", "מהן", "דם:"]) ∧
    (included c false = false ∧ included true true = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.TheHornRegionInRavPappasGloss
