import VerifiedTalmud.Catalog
/-! 140b:13–14. The flags mark a hovering mother, wings touching the nest, and viable young. A hovering mother whose wings touch the nest must be sent; otherwise one is exempt. The verse compares the eggs to the young: as the young are viable, so the eggs; with no viable young one is exempt. -/
namespace Talmud.MotherHoveringOverTheNest
open Catalog

def paragraph13 : List String := ["מתני׳", "היתה", "מעופפת", "בזמן", "שכנפיה", "נוגעות", "בקן", "חייב", "לשלח", "אין", "כנפיה", "נוגעות", "בקן", "פטור", "מלשלח", "אין", "שם", "אלא", "אפרוח", "אחד", "או", "ביצה", "אחת", "חייב", "לשלח", "שנאמר", "קן", "קן", "מכל", "מקום"]
def paragraph14 : List String := ["היו", "שם", "אפרוחים", "מפריחים", "או", "ביצים", "מוזרות", "פטור", "מלשלח", "שנאמר", "(דברים", "כב,", "ו)", "והאם", "רובצת", "על", "האפרוחים", "או", "על", "הביצים", "מה", "אפרוחים", "בני", "קיימא", "אף", "ביצים", "בני", "קיימא", "יצאו", "מוזרות", "ומה", "הביצים", "צריכין", "לאמן", "אף", "האפרוחין", "צריכין", "לאמן", "יצאו", "מפריחין:"]

def words : List String := paragraph13 ++ paragraph14
abbrev mustSend (hovering wingsTouch viableYoung : Bool) := (!hovering || wingsTouch) && viableYoung

theorem textualCase  :
    ((words.drop 3).take 6 = ["בזמן", "שכנפיה", "נוגעות", "בקן", "חייב", "לשלח"]) ∧
    (mustSend true true true = true ∧ mustSend true false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (h w : Bool) :
    ((words.drop 34).take 5 = ["או", "ביצים", "מוזרות", "פטור", "מלשלח"]) ∧
    (mustSend h w false = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases w <;> decide

end Talmud.MotherHoveringOverTheNest
