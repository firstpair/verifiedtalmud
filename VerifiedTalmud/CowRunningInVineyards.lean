import VerifiedTalmud.Catalog
/-! 31a:1. The flag says whether running. Not lost. -/
namespace Talmud.CowRunningInVineyards
open Catalog

def words : List String := ["באסרטיא", "ופרה", "רצה", "בין", "הכרמים", "הרי", "זו", "אבידה", "טלית", "בצד", "גדר", "קרדום", "בצד", "גדר", "ופרה", "רועה", "בין", "הכרמים", "אין", "זו", "אבידה", "ג'", "ימים", "זה", "אחר", "זה", "הרי", "זו", "אבידה", "ראה", "מים", "ששוטפין", "ובאין", "הרי", "זה", "גודר", "בפניהם"]

abbrev lost5501 (running : Bool) : Bool := running

theorem textualCase  :
    ((words.drop 1).take 7 = ["ופרה", "רצה", "בין", "הכרמים", "הרי", "זו", "אבידה"]) ∧
    (lost5501 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 14).take 7 = ["ופרה", "רועה", "בין", "הכרמים", "אין", "זו", "אבידה"]) ∧
    (lost5501 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CowRunningInVineyards
