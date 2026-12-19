import VerifiedTalmud.Catalog
/-! 5b:4–5. Seclusion. Nothing. -/
namespace Talmud.SpeakingIsNothing
open Catalog

def paragraph4 : List String := ["[כיצד", "מקנא", "לה", "כו']:", "הא", "גופא", "קשיא", "אמרת", "אמר", "לה", "בפני", "שנים", "אל", "תדברי", "עם", "איש", "פלוני", "זה", "אלמא", "דבור", "סתירה", "הוא"]
def paragraph5 : List String := ["והדר", "תני", "דיברה", "עמו", "עדיין", "מותרת", "לביתה", "ומותרת", "לאכול", "בתרומה", "אלמא", "דבור", "לא", "כלום", "הוא"]

def words : List String := paragraph4 ++ paragraph5
abbrev permitted4866 : Bool := true

theorem textualCase  :
    ((words.drop 18).take 4 = ["אלמא", "דבור", "סתירה", "הוא"]) ∧
    (permitted4866 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 32).take 5 = ["אלמא", "דבור", "לא", "כלום", "הוא"]) ∧
    (permitted4866 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SpeakingIsNothing
