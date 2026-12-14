import VerifiedTalmud.Catalog
/-! 44a:12–13. For thirty days it is exempt and afterwards obligated. A guest at an inn in the Land of Israel or a renter abroad is exempt for thirty days; one who rents in the Land of Israel must put it up at once, for the settlement of the Land. -/
namespace Talmud.BorrowedGarmentAndRentedHouse
open Catalog

def paragraph12 : List String := ["אמר", "רב", "יהודה", "טלית", "שאולה", "כל", "שלשים", "יום", "פטורה", "מן", "הציצית", "מיכן", "ואילך", "חייבת"]
def paragraph13 : List String := ["תניא", "נמי", "הכי", "הדר", "בפונדקי", "בא\"י", "והשוכר", "בית", "בח\"ל", "כל", "שלשים", "יום", "פטור", "מן", "המזוזה", "מיכן", "ואילך", "חייב", "אבל", "השוכר", "בית", "בא\"י", "עושה", "מזוזה", "לאלתר", "משום", "יישוב", "דא\"י:"]

def words : List String := paragraph12 ++ paragraph13
abbrev tzitzitDue (days : Nat) : Bool := decide (30 < days)
abbrev mezuzaDue (days : Nat) (rentInIsrael : Bool) : Bool := rentInIsrael || decide (30 < days)

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 0).take 4 = ["אמר", "רב", "יהודה", "טלית"]) else
  false

theorem textualCase  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 3).take 8 = ["טלית", "שאולה", "כל", "שלשים", "יום", "פטורה", "מן", "הציצית"]) ∧
    (tzitzitDue 30 = false ∧ tzitzitDue 31 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 36).take 5 = ["עושה", "מזוזה", "לאלתר", "משום", "יישוב"]) ∧
    (mezuzaDue 1 true = true ∧ mezuzaDue 10 false = false ∧ mezuzaDue 31 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BorrowedGarmentAndRentedHouse
