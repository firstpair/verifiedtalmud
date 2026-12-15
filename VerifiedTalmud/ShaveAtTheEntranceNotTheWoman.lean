import VerifiedTalmud.Catalog
/-! 45a:15. The first flag marks a male nazirite, the second shaving in the Sanctuary. The verse teaches that a male nazirite shaves there and a female does not. The flags are as before. Rabbi Shimon Shezuri reads the verse as about who shaves, not about the place; outside, both may shave. -/
namespace Talmud.ShaveAtTheEntranceNotTheWoman
open Catalog

def words : List String := ["ר\"ש", "שזורי", "אומר", "וגלח", "הנזיר", "פתח", "אהל", "מועד", "ולא", "נזירה"]

abbrev shaves (male inSanctuary : Bool) : Bool := male || !inSanctuary

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-shezuri» then decide ((words.drop 0).take 3 = ["ר\"ש", "שזורי", "אומר"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-shimon-shezuri» = true ∧
     (words.drop 5).take 5 = ["פתח", "אהל", "מועד", "ולא", "נזירה"]) ∧
    (shaves m true = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-shimon-shezuri» = true ∧
     (words.drop 0).take 5 = ["ר\"ש", "שזורי", "אומר", "וגלח", "הנזיר"]) ∧
    (shaves m false = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.ShaveAtTheEntranceNotTheWoman
