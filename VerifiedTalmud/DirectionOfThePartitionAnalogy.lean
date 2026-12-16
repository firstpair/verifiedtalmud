import VerifiedTalmud.Catalog
/-! 51b:16. For the items and cults under discussion this rejected reading would permit the items on either side. The answer extends the inside prohibition outward. The two proposals agree on uniform treatment but give opposite results. -/
namespace Talmud.DirectionOfThePartitionAnalogy
open Catalog

def words : List String := ["למאי", "אילימא", "דאפי'", "פנים", "כחוץ", "דמי", "ושרי", "השתא", "פעורי", "מפערין", "קמיה", "מים", "ומלח", "לא", "מקרבין", "ליה", "אלא", "אפי'", "חוץ", "כבפנים", "דמי", "ואסור:"]

abbrev prohibited111 (extendInward _inside : Bool) := let ordinary := fun i : Bool => i; ordinary (if extendInward then false else true)

theorem textualCase (i : Bool) :
    ((words.drop 1).take 6 = ["אילימא", "דאפי'", "פנים", "כחוץ", "דמי", "ושרי"]) ∧
    (prohibited111 true i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (i : Bool) :
    ((words.drop 16).take 6 = ["אלא", "אפי'", "חוץ", "כבפנים", "דמי", "ואסור:"]) ∧
    (prohibited111 false i ≠ prohibited111 true i) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.DirectionOfThePartitionAnalogy
