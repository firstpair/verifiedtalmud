import VerifiedTalmud.Catalog
/-! 51b:7. The five labels follow the order of the aligned account of the separate seating groups. Model recognition as selecting the matching trade. This gives a unique destination without assuming a particular income. -/
namespace Talmud.TheFiveTradesAndTheirSeats
open Catalog

def words : List String := ["ולא", "היו", "יושבין", "מעורבין", "אלא", "זהבין", "בפני", "עצמן", "וכספין", "בפני", "עצמן", "ונפחין", "בפני", "עצמן", "וטרסיים", "בפני", "עצמן", "וגרדיים", "בפני", "עצמן", "וכשעני", "נכנס", "שם", "היה", "מכיר", "בעלי", "אומנתו", "ונפנה", "לשם", "ומשם", "פרנסתו", "ופרנסת", "אנשי", "ביתו"]

inductive Trade where | gold | silver | iron | copper | weaving deriving DecidableEq
abbrev groups := [Trade.gold,.silver,.iron,.copper,.weaving]

theorem textualCase  :
    ((words.drop 5).take 6 = ["זהבין", "בפני", "עצמן", "וכספין", "בפני", "עצמן"] ∧
     (words.drop 11).take 9 = ["ונפחין", "בפני", "עצמן", "וטרסיים", "בפני", "עצמן", "וגרדיים", "בפני", "עצמן"]) ∧
    (groups.length = 5 ∧ groups.Nodup) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 23).take 6 = ["היה", "מכיר", "בעלי", "אומנתו", "ונפנה", "לשם"]) ∧
    ((groups.map (fun t => groups.count t)) = [1,1,1,1,1]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheFiveTradesAndTheirSeats
