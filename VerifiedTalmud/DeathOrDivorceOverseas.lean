import VerifiedTalmud.Catalog
/-! 107b:5–6. The flag says whether she claims divorce rather than death. Up to her marriage contract, because she caused her own loss. -/
namespace Talmud.DeathOrDivorceOverseas
open Catalog

def paragraph5 : List String := ["תא", "שמע", "האשה", "שהלכה", "היא", "ובעלה", "למדינת", "הים", "ובאת", "ואמרה", "מת", "בעלי", "רצתה", "ניזונת", "רצתה", "גובה", "כתובתה", "גירשני", "בעלי", "מתפרנסת", "והולכת", "עד", "כדי", "כתובתה"]
def paragraph6 : List String := ["הכא", "נמי", "כששמעו", "בו", "שמת", "ומאי", "שנא", "עד", "כדי", "כתובתה", "דאיהי", "היא", "דאפסידה", "אנפשה"]

def words : List String := paragraph5 ++ paragraph6
abbrev capped2273 (divorced : Bool) := divorced

theorem textualCase  :
    ((words.drop 10).take 7 = ["מת", "בעלי", "רצתה", "ניזונת", "רצתה", "גובה", "כתובתה"]) ∧
    (capped2273 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 17).take 7 = ["גירשני", "בעלי", "מתפרנסת", "והולכת", "עד", "כדי", "כתובתה"]) ∧
    (capped2273 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DeathOrDivorceOverseas
