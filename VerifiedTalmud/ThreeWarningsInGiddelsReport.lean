import VerifiedTalmud.Catalog
/-! 127a:15. Retain the order of transmission. Treat these regional sayings as reported rhetoric. Count the repeated verb in the two travel examples. -/
namespace Talmud.ThreeWarningsInGiddelsReport
open Catalog

def words : List String := ["אמר", "רב", "גידל", "אמר", "רב", "נרשאה", "נשקיך", "מני", "ככיך", "נהר", "פקודאה", "לוייך", "מגלימא", "שפירא", "דחזי", "עלך", "פומבדיתאה", "לוייך", "אשני", "אושפיזך"]

abbrev transmission := («rav-giddel»,«rav»)
abbrev travel := words.drop 9
abbrev repeated := travel.filter (· == "לוייך")

def inPassage (p : Person) : Bool :=
  if p = «rav-giddel» then decide ((words.drop 1).take 2 = ["רב", "גידל"]) else
  if p = «rav» then decide ((words.drop 4).take 1 = ["רב"]) else
  false

theorem textualCase  :
    (inPassage «rav-giddel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 0).take 5 = ["אמר", "רב", "גידל", "אמר", "רב"] ∧
     (words.drop 5).take 4 = ["נרשאה", "נשקיך", "מני", "ככיך"]) ∧
    (transmission = («rav-giddel»,«rav») ∧ «rav-giddel» ≠ «rav») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-giddel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 9).take 3 = ["נהר", "פקודאה", "לוייך"] ∧
     (words.drop 16).take 4 = ["פומבדיתאה", "לוייך", "אשני", "אושפיזך"]) ∧
    (repeated.length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreeWarningsInGiddelsReport
