import VerifiedTalmud.Catalog
/-! 5b:1–2. Not to be troubled. Paid. -/
namespace Talmud.PresumedPaid
open Catalog

def paragraph1 : List String := ["כי", "היכי", "דלא", "ליטרדן"]
def paragraph2 : List String := ["תנן", "בחזקת", "שנתן", "עד", "שיביא", "ראיה", "שלא", "נתן"]

def words : List String := paragraph1 ++ paragraph2
abbrev paid4335 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 4 = ["כי", "היכי", "דלא", "ליטרדן"]) ∧
    (paid4335 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 7 = ["בחזקת", "שנתן", "עד", "שיביא", "ראיה", "שלא", "נתן"]) ∧
    (paid4335 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PresumedPaid
