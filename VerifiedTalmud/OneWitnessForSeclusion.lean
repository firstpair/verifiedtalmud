import VerifiedTalmud.Catalog
/-! 2a:12–13. Speaks of two. Not one witness. -/
namespace Talmud.OneWitnessForSeclusion
open Catalog

def paragraph12 : List String := ["מדאורייתא", "מנלן", "דמהימן", "עד", "אחד", "דתנו", "רבנן", "(במדבר", "ה,", "יג)", "ועד", "אין", "בה", "בשנים", "הכתוב", "מדבר"]
def paragraph13 : List String := ["או", "אינו", "אלא", "אפילו", "באחד", "ת\"ל", "(דברים", "יט,", "טו)", "לא", "יקום", "עד", "אחד", "באיש"]

def words : List String := paragraph12 ++ paragraph13
abbrev witnesses4910 : Nat := 2

theorem textualCase  :
    ((words.drop 10).take 6 = ["ועד", "אין", "בה", "בשנים", "הכתוב", "מדבר"]) ∧
    (witnesses4910 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 25).take 5 = ["לא", "יקום", "עד", "אחד", "באיש"]) ∧
    (witnesses4910 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OneWitnessForSeclusion
