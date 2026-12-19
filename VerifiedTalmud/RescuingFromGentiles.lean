import VerifiedTalmud.Catalog
/-! 11a:1. Animals and slaves. It is like rescuing. -/
namespace Talmud.RescuingFromGentiles
open Catalog

def words : List String := ["ליריד", "של", "עכו\"ם", "ולוקחים", "בהמה", "עבדים", "ושפחות", "בתים", "שדות", "וכרמים", "וכותב", "ומעלה", "בערכאות", "שלהן", "מפני", "שהוא", "כמציל", "מידן"]

abbrev permitted3561 : Bool := true

theorem textualCase  :
    ((words.drop 3).take 4 = ["ולוקחים", "בהמה", "עבדים", "ושפחות"]) ∧
    (permitted3561 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 14).take 4 = ["מפני", "שהוא", "כמציל", "מידן"]) ∧
    (permitted3561 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RescuingFromGentiles
