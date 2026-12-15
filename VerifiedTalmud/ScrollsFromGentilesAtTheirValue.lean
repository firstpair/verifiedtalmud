import VerifiedTalmud.Catalog
/-! 45a:23. The flags mark that the seller is a gentile and that he asks more than their value. They are not bought from gentiles above their value. Same flags. At or below their value the purchase is allowed. -/
namespace Talmud.ScrollsFromGentilesAtTheirValue
open Catalog

def words : List String := ["מתני׳", "ואין", "לוקחין", "ספרים", "תפילין", "ומזוזות", "מן", "העובדי", "כוכבים", "יותר", "על", "כדי", "דמיהן"]

abbrev mayBuy (fromGentile overValue : Bool) : Bool := !(fromGentile && overValue)

theorem textualCase (o : Bool) :
    ((words.drop 1).take 8 = ["ואין", "לוקחין", "ספרים", "תפילין", "ומזוזות", "מן", "העובדי", "כוכבים"]) ∧
    (mayBuy true o = true ↔ o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (g : Bool) :
    ((words.drop 9).take 4 = ["יותר", "על", "כדי", "דמיהן"]) ∧
    (mayBuy g false = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.ScrollsFromGentilesAtTheirValue
