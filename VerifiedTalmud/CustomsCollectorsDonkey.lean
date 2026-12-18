import VerifiedTalmud.Catalog
/-! 114a:5. The flag says whether the owners despaired. His, if the owners despaired. -/
namespace Talmud.CustomsCollectorsDonkey
open Catalog

def words : List String := ["מתני׳", "נטלו", "מוכסין", "את", "חמורו", "ונתנו", "לו", "חמור", "אחר", "נטלו", "לסטים", "את", "כסותו", "ונתנו", "לו", "כסות", "אחרת", "הרי", "אלו", "שלו", "מפני", "שהבעלים", "מתייאשין", "מהן:", "המציל", "מן", "הנהר", "או", "מן", "הגייס", "או", "מן", "הלסטין", "אם", "נתייאשו", "הבעלים", "הרי", "אלו", "שלו", "וכן", "נחיל", "של", "דבורים", "אם", "נתייאשו", "הרי", "אלו", "שלו"]

abbrev his2875 (despaired : Bool) : Bool := despaired

theorem textualCase  :
    ((words.drop 1).take 8 = ["נטלו", "מוכסין", "את", "חמורו", "ונתנו", "לו", "חמור", "אחר"]) ∧
    (his2875 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 24).take 15 = ["המציל", "מן", "הנהר", "או", "מן", "הגייס", "או", "מן", "הלסטין", "אם", "נתייאשו", "הבעלים", "הרי", "אלו", "שלו"]) ∧
    (his2875 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CustomsCollectorsDonkey
