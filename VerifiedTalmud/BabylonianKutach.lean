import VerifiedTalmud.Catalog
/-! 42a:15. Babylonian kutach. Scribes’ glue. -/
namespace Talmud.BabylonianKutach
open Catalog

def words : List String := ["מתני׳", "ואלו", "עוברין", "בפסח", "כותח", "הבבלי", "ושכר", "המדי", "וחומץ", "האדומי", "וזיתום", "המצרי", "וזומן", "של", "צבעים", "ועמילן", "של", "טבחים", "וקולן", "של", "סופרים"]

abbrev transgress3526 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 6 = ["מתני׳", "ואלו", "עוברין", "בפסח", "כותח", "הבבלי"]) ∧
    (transgress3526 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 18).take 3 = ["וקולן", "של", "סופרים"]) ∧
    (transgress3526 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BabylonianKutach
