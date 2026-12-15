import VerifiedTalmud.Catalog
/-! 6b:12. The valley and partitions are described in Shabbat 7a:1. Here the speaker precedes the reporting verb. Use the ten-handbreadth premise from 7a with all other enclosure conditions fixed. This tests height only. -/
namespace Talmud.AshisIntroductionToTheEnclosedValley
open Catalog

def words : List String := ["רב", "אשי", "אמר"]

abbrev speaker := «rav-ashi»
abbrev highEnough (height : Nat) := 10 ≤ height

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 0).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase  :
    (inPassage «rav-ashi» = true ∧
     (words.drop 0).take 3 = ["רב", "אשי", "אמר"]) ∧
    (speaker = «rav-ashi» ∧ words.drop 2 = ["אמר"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (h : Nat) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 0).take 3 = ["רב", "אשי", "אמר"]) ∧
    ((¬ highEnough h ∧ highEnough (h+1)) ↔ h = 9) := by
  refine ⟨by decide, ?_⟩
  unfold highEnough
  omega

end Talmud.AshisIntroductionToTheEnclosedValley
