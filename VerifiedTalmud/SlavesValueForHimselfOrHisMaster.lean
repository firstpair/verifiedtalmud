import VerifiedTalmud.Catalog
/-! 86a:9. Recipients: 1 the slave, 2 in dispute; flags: value fell for the slave himself, for his master. Cutting the tip of his ear or nose goes all to the slave. That is the dispute of Abaye and Rava (Rava, written ורבא: with the colon attached, is left out of the person list). -/
namespace Talmud.SlavesValueForHimselfOrHisMaster
open Catalog

def words : List String := ["פשיטא", "פיחת", "אצל", "עצמו", "ואצל", "רבו", "לא", "פיחת", "היכי", "דמי", "דפסקיה", "לריש", "אוניה", "או", "לריש", "נחיריה", "הכל", "לעצמו", "פיחת", "אצל", "רבו", "פלוגתא", "דאביי", "ורבא:"]

abbrev recipient (reducedForSelf reducedForMaster : Bool) : Nat := if reducedForMaster then 2 else if reducedForSelf then 1 else 0

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 22).take 1 = ["דאביי"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     (words.drop 1).take 7 = ["פיחת", "אצל", "עצמו", "ואצל", "רבו", "לא", "פיחת"]) ∧
    (recipient true false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     (words.drop 18).take 5 = ["פיחת", "אצל", "רבו", "פלוגתא", "דאביי"]) ∧
    (recipient true true = 2 ∧ recipient false true = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SlavesValueForHimselfOrHisMaster
