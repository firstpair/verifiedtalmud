import VerifiedTalmud.Catalog
/-! 39a:3. The flag says whether they are zav days. Presumed impure. -/
namespace Talmud.ZavDaysPresumedImpure
open Catalog

def words : List String := ["אבל", "ימי", "הזב", "והזבה", "ושומרת", "יום", "כנגד", "יום", "הרי", "אלו", "בחזקת", "טומאה"]

abbrev presumedImpure3440 (zavDays : Bool) : Bool := zavDays

theorem textualCase  :
    ((words.drop 0).take 4 = ["אבל", "ימי", "הזב", "והזבה"]) ∧
    (presumedImpure3440 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 8).take 4 = ["הרי", "אלו", "בחזקת", "טומאה"]) ∧
    (presumedImpure3440 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ZavDaysPresumedImpure
