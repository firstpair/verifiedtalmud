import VerifiedTalmud.Catalog
/-! 34a:9. Rava contrasts two discharges of a gentile man. -/
namespace Talmud.TwoDischarges
open Catalog

def words : List String := ["אמר", "רבא", "זובו", "טמא", "אפילו", "לב\"ש", "קריו", "טהור", "אפילו", "לב\"ה"]

def clauses (p : Person) := if p = «rava» then (words.drop 2).take 4 :: [words.drop 6] else []
theorem qualities : (clauses «rava»).map (·.take 2) = [["זובו","טמא"],["קריו","טהור"]] := by decide
theorem concessions : (clauses «rava»).map (·.drop 2) =
    [["אפילו","לב\"ש"],["אפילו","לב\"ה"]] := by decide

end Talmud.TwoDischarges
