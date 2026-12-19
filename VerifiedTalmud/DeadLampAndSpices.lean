import VerifiedTalmud.Catalog
/-! 53a:26. No blessing. Honor. -/
namespace Talmud.DeadLampAndSpices
open Catalog

def words : List String := ["אין", "מברכין", "לא", "על", "הנר", "ולא", "על", "הבשמים", "של", "מתים:", "מ\"ט", "נר", "לכבוד", "הוא", "דעבידא", "בשמים", "לעבורי", "ריחא", "הוא", "דעבידי"]

abbrev bless5097 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 10 = ["אין", "מברכין", "לא", "על", "הנר", "ולא", "על", "הבשמים", "של", "מתים:"]) ∧
    (bless5097 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 11).take 4 = ["נר", "לכבוד", "הוא", "דעבידא"]) ∧
    (bless5097 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DeadLampAndSpices
