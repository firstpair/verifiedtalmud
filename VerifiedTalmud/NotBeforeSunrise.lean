import VerifiedTalmud.Catalog
/-! 20a:7. The number codes the status: 2 for proper ab initio, 1 for valid after the fact, 0 for invalid. Ab initio these wait for sunrise. All of them done from dawn are valid after the fact. -/
namespace Talmud.NotBeforeSunrise
open Catalog

def words : List String := ["מתני׳", "אין", "קורין", "את", "המגילה", "ולא", "מלין", "ולא", "טובלין", "ולא", "מזין", "וכן", "שומרת", "יום", "כנגד", "יום", "לא", "תטבול", "עד", "שתנץ", "החמה", "וכולן", "שעשו", "משעלה", "עמוד", "השחר", "כשר:"]

abbrev status (afterDawn afterSunrise : Bool) : Nat := if afterSunrise then 2 else if afterDawn then 1 else 0

theorem textualCase  :
    ((words.drop 1).take 10 = ["אין", "קורין", "את", "המגילה", "ולא", "מלין", "ולא", "טובלין", "ולא", "מזין"]) ∧
    (status true true = 2 ∧ status false false = 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 21).take 5 = ["וכולן", "שעשו", "משעלה", "עמוד", "השחר"]) ∧
    (status true false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NotBeforeSunrise
