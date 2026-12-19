import VerifiedTalmud.Catalog
/-! 47b:9–10. Asked. Prepare. -/
namespace Talmud.MuktzeTorahLaw
open Catalog

def paragraph9 : List String := ["אלא", "אפיק", "הבערה", "ועייל", "עצי", "מוקצה"]
def paragraph10 : List String := ["ומוקצה", "דאורייתא", "הוא", "א\"ל", "אין", "דכתיב", "(שמות", "טז,", "ה)", "והיה", "ביום", "הששי", "והכינו", "את", "אשר", "יביאו", "ואזהרתה", "מהכא", "(שמות", "כ,", "ט)", "מלא", "תעשה", "כל", "מלאכה"]

def words : List String := paragraph9 ++ paragraph10
abbrev torah5079 : Bool := true

theorem textualCase  :
    ((words.drop 6).take 3 = ["ומוקצה", "דאורייתא", "הוא"]) ∧
    (torah5079 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 15).take 7 = ["והיה", "ביום", "הששי", "והכינו", "את", "אשר", "יביאו"]) ∧
    (torah5079 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MuktzeTorahLaw
