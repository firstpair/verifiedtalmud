import VerifiedTalmud.Catalog
/-! 22a:7. The flags mark the slave’s family and the master’s. “He loves you and your household” requires the master to have one. The flags mark love of the master and love of wife and children. “I love my master, my wife and my children” requires the slave to have them too. -/
namespace Talmud.PiercedWhenBothHaveFamilies
open Catalog

def words : List String := ["ת\"ר", "לו", "אשה", "ובנים", "ולרבו", "אין", "אשה", "ובנים", "אינו", "נרצע", "שנאמר", "(דברים", "טו,", "טז)", "כי", "אהבך", "ואת", "ביתך", "לרבו", "אשה", "ובנים", "ולו", "אין", "אשה", "ובנים", "אינו", "נרצע", "שנאמר", "אהבתי", "את", "אדוני", "את", "אשתי", "ואת", "בני"]

abbrev pierced (slaveFamily masterFamily : Bool) := slaveFamily && masterFamily
abbrev lovesBoth (master household : Bool) := master && household

theorem textualCase (m : Bool) :
    ((words.drop 1).take 9 = ["לו", "אשה", "ובנים", "ולרבו", "אין", "אשה", "ובנים", "אינו", "נרצע"]) ∧
    (pierced true false = false ∧ pierced false m = false ∧ pierced true true = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (m : Bool) :
    ((words.drop 28).take 7 = ["אהבתי", "את", "אדוני", "את", "אשתי", "ואת", "בני"]) ∧
    (lovesBoth true true = true ∧ lovesBoth m false = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.PiercedWhenBothHaveFamilies
