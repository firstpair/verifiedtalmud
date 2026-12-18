import VerifiedTalmud.Catalog
/-! 51a:9. The flag says whether both baraitot speak of the same drink. One speaks of wine, the other of beer. -/
namespace Talmud.AsparagusWithBread
open Catalog

def words : List String := ["והתניא", "אין", "סומכין", "אותו", "אלא", "בפת", "לא", "קשיא", "הא", "בדחמרא", "הא", "בדשכרא"]

abbrev conflict2501 (sameDrink : Bool) : Bool := sameDrink

theorem textualCase  :
    ((words.drop 0).take 6 = ["והתניא", "אין", "סומכין", "אותו", "אלא", "בפת"]) ∧
    (conflict2501 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 6 = ["לא", "קשיא", "הא", "בדחמרא", "הא", "בדשכרא"]) ∧
    (conflict2501 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AsparagusWithBread
