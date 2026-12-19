import VerifiedTalmud.Catalog
/-! 79a:3. Given. No blessing. -/
namespace Talmud.LessThanEggOutsideSukkah
open Catalog

def words : List String := ["וכשנתנו", "לו", "לר'", "צדוק", "אוכל", "פחות", "מכביצה", "נטלו", "במפה", "ואכלו", "חוץ", "לסוכה", "ולא", "בירך", "אחריו"]

abbrev blessed4546 : Bool := false

theorem textualCase  :
    ((words.drop 4).take 3 = ["אוכל", "פחות", "מכביצה"]) ∧
    (blessed4546 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 6 = ["ואכלו", "חוץ", "לסוכה", "ולא", "בירך", "אחריו"]) ∧
    (blessed4546 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LessThanEggOutsideSukkah
