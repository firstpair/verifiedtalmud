import VerifiedTalmud.Catalog
/-! 101a:9–10. Footwear 0 is a shoe, 1 a felt sock, 2 a sandal with a heel, 3 a sandal without one; the flag marks a shoe on a leg cut off below the knee or whole. A shoe or a heeled sandal is valid, a felt sock or a heelless sandal invalid. On a stump above the knee the ḥalitza is invalid even with a shoe. -/
namespace Talmud.HalitzaShoeRules
open Catalog

def paragraph9 : List String := ["מתני׳", "מצות", "חליצה", "בשלשה", "דיינין", "ואפילו", "שלשתן", "הדיוטות", "חלצה", "במנעל", "חליצתה", "כשרה", "באנפיליא", "חליצתה", "פסולה", "בסנדל", "שיש", "לו", "עקב", "כשר", "ושאין", "לו", "עקב", "פסול"]
def paragraph10 : List String := ["מן", "הארכובה", "ולמטה", "חליצה", "כשרה", "מן", "הארכובה", "ולמעלה", "חליצה", "פסולה", "חלצה", "בסנדל", "שאין", "שלו", "או", "בסנדל", "של", "עץ", "או", "בשל", "שמאל", "בימין", "חליצה", "כשרה", "חלצה", "בגדול", "שהוא", "יכול", "להלוך", "בו", "או", "בקטן", "שהוא", "חופה", "את", "רוב", "רגלו", "חליצתה", "כשרה:"]

def words : List String := paragraph9 ++ paragraph10
abbrev halitzaValid (footwear : Nat) (belowKnee : Bool) : Bool := (decide (footwear = 0) || decide (footwear = 2)) && belowKnee

theorem textualCase  :
    ((words.drop 8).take 7 = ["חלצה", "במנעל", "חליצתה", "כשרה", "באנפיליא", "חליצתה", "פסולה"]) ∧
    (halitzaValid 0 true = true ∧ halitzaValid 1 true = false ∧ halitzaValid 2 true = true ∧ halitzaValid 3 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 29).take 5 = ["מן", "הארכובה", "ולמעלה", "חליצה", "פסולה"]) ∧
    (halitzaValid 0 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HalitzaShoeRules
