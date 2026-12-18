import VerifiedTalmud.Catalog
/-! 147a:5. The flag says whether the carrier is a shopkeeper. Everyone; it is just his way. -/
namespace Talmud.ShopkeepersCoinsInHisCloak
open Catalog

def words : List String := ["וחנוני", "היוצא", "במעות", "הצרורין", "לו", "בסדינו", "חייב", "חטאת", "ולא", "חנוני", "בלבד", "אמרו", "אלא", "כל", "אדם", "אלא", "שדרכו", "של", "חנוני", "לצאת", "כך", "והרטנין", "יוצאין", "בסודרין", "שעל", "כתיפן", "ולא", "רטנין", "בלבד", "אמרו", "אלא", "כל", "אדם", "אלא", "שדרכן", "של", "רטנין", "לצאת", "בכך"]

abbrev liable2574 (shopkeeper : Bool) : Bool := true

theorem textualCase  :
    ((words.drop 0).take 8 = ["וחנוני", "היוצא", "במעות", "הצרורין", "לו", "בסדינו", "חייב", "חטאת"]) ∧
    (liable2574 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 8).take 7 = ["ולא", "חנוני", "בלבד", "אמרו", "אלא", "כל", "אדם"]) ∧
    (liable2574 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ShopkeepersCoinsInHisCloak
