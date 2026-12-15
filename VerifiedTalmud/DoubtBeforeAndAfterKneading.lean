import VerifiedTalmud.Catalog
/-! 6b:13–14. Fix dough in the Land of Israel and vary whether the kneading milestone has been reached. Compare the ordinary remainder only. Separate the status of the removed portion from the dough still awaiting separation. -/
namespace Talmud.DoubtBeforeAndAfterKneading
open Catalog

def paragraph13 : List String := ["תנן", "התם", "נולד", "לה", "ספק", "טומאה", "עד", "שלא", "גלגלה", "תעשה", "בטומאה", "משגלגלה", "תעשה", "בטהרה"]
def paragraph14 : List String := ["עד", "שלא", "גלגלה", "תעשה", "בטומאה", "חולין", "נינהו", "ומותר", "לגרום", "טומאה", "לחולין", "שבארץ", "ישראל", "משגלגלה", "תעשה", "בטהרה", "חולין", "הטבולין", "לחלה", "כחלה", "דמו", "ואסור", "לגרום", "טומאה", "לחלה"]

def words : List String := paragraph13 ++ paragraph14
abbrev treatAsHalla (kneaded separated : Bool) := kneaded && !separated
abbrev mayCause (kneaded separated : Bool) := !treatAsHalla kneaded separated

theorem textualCase (k : Bool) :
    ((words.drop 6).take 8 = ["עד", "שלא", "גלגלה", "תעשה", "בטומאה", "משגלגלה", "תעשה", "בטהרה"]) ∧
    (mayCause k false = true ↔ k = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (k s : Bool) :
    ((words.drop 30).take 9 = ["חולין", "הטבולין", "לחלה", "כחלה", "דמו", "ואסור", "לגרום", "טומאה", "לחלה"]) ∧
    (mayCause k s = false ↔ k = true ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases s <;> decide

end Talmud.DoubtBeforeAndAfterKneading
