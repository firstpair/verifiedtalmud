import VerifiedTalmud.Catalog
/-! 44a:13. Yes: whether she has a father without an entrance or an entrance without a father, she is stoned. The flags mark a father, a father’s entrance and a betrothed adulteress. “The entrance of her father’s house” was said only as a mitzva, where it exists. -/
namespace Talmud.StonedThoughSheHasNoFathersEntrance
open Catalog

def words : List String := ["יש", "לה", "אב", "ואין", "לה", "פתח", "בית", "האב", "יש", "לה", "פתח", "בית", "האב", "ואין", "לה", "אב", "הרי", "זו", "בסקילה", "לא", "נאמר", "(דברים", "כב,", "כא)", "פתח", "בית", "אב", "אלא", "למצוה:"]

abbrev place (hasFather hasEntrance : Bool) : String := if hasFather && hasEntrance then "father’s entrance" else "elsewhere"
abbrev punishment (betrothedAdulteress : Bool) : String := if betrothedAdulteress then "stoning" else "none"

theorem textualCase  :
    ((words.drop 16).take 3 = ["הרי", "זו", "בסקילה"]) ∧
    (punishment true = "stoning" ∧ place true false = "elsewhere" ∧ place false true = "elsewhere") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 19).take 2 = ["לא", "נאמר"]) ∧
    (place true true = "father’s entrance") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.StonedThoughSheHasNoFathersEntrance
