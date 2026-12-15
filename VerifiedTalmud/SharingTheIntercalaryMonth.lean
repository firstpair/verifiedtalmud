import VerifiedTalmud.Catalog
/-! 102b:1. Use half-dinars as units. The renter pays one unit and the landlord forgoes one unit under the joint ruling. Assume the disputed amount is twice a whole number of units. Equal division determines both shares. -/
namespace Talmud.SharingTheIntercalaryMonth
open Catalog

def words : List String := ["ובא", "מעשה", "לפני", "רבן", "שמעון", "בן", "גמליאל", "ולפני", "ר'", "יוסי", "ואמרו", "יחלוקו", "את", "חדש", "העיבור:"]

abbrev judges := [«rabban-shimon-b-gamliel-(ii)»,«rabbi-yose-b-chalafta»]
abbrev splitRent (charge loss rate : Nat) := charge = loss ∧ charge + loss = rate

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 3).take 4 = ["רבן", "שמעון", "בן", "גמליאל"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 8).take 2 = ["ר'", "יוסי"]) else
  false

theorem textualCase  :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 2).take 8 = ["לפני", "רבן", "שמעון", "בן", "גמליאל", "ולפני", "ר'", "יוסי"] ∧
     (words.drop 11).take 4 = ["יחלוקו", "את", "חדש", "העיבור:"]) ∧
    (judges.Nodup ∧ splitRent 1 1 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c l n : Nat) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 11).take 4 = ["יחלוקו", "את", "חדש", "העיבור:"]) ∧
    (splitRent c l (2*n) ↔ c = n ∧ l = n) := by
  refine ⟨by decide, ?_⟩
  unfold splitRent
  omega

end Talmud.SharingTheIntercalaryMonth
