import VerifiedTalmud.Catalog
/-! 36a:6. The first flag records the head pointing south, the second that the head is turned. Rav answers that its head is turned. A true flag means Abaye’s decree applies, out of concern that it will drop dung. -/
namespace Talmud.HeadTurnedForConfession
open Catalog

def words : List String := ["ראשו", "לדרום", "ופניו", "למערב", "היכי", "משכחת", "לה", "אמר", "רב", "בעוקם", "את", "ראשו", "ונוקמיה", "להדיא", "אמר", "אביי", "גזירה", "שמא", "ירביץ", "גללים"]

abbrev facesWest (bodySouth turned : Bool) := !bodySouth || turned
abbrev placedStraight (decree : Bool) := !decree

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 7).take 3 = ["אמר", "רב", "בעוקם"]) else
  if p = «abaye» then decide ((words.drop 15).take 1 = ["אביי"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rav» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 0).take 4 = ["ראשו", "לדרום", "ופניו", "למערב"] ∧
     (words.drop 9).take 3 = ["בעוקם", "את", "ראשו"]) ∧
    (facesWest true t = true ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (d : Bool) :
    (inPassage «rav» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 16).take 4 = ["גזירה", "שמא", "ירביץ", "גללים"]) ∧
    (placedStraight d = false ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.HeadTurnedForConfession
