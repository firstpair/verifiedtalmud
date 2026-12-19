import VerifiedTalmud.Catalog
/-! 30a:9. Assume neither occurrence was ordered, and the owner welcomes only the second. Test the difference between personal direction and the owner’s interest as the decisive feature. Use the condition expressed in 30a:11. For spontaneous occurrences a test based on the owner’s satisfaction diverges from one treating every occurrence as disqualifying exactly when the owner has no such interest. -/
namespace Talmud.TheBirdAndTheOwnersInterest
open Catalog

def words : List String := ["הא", "לא", "דמיא", "אלא", "להא", "דתנן", "שכן", "עליה", "עוף", "כשירה", "עלה", "עליה", "זכר", "פסולה", "מאי", "טעמא"]

def context30ap10 : List String := ["כדרב", "פפא", "דאמר", "רב", "פפא", "אי", "כתיב", "עובד", "וקרינן", "עובד", "הוה", "אמינא", "אפילו", "ממילא", "ואי", "כתיב", "עבד", "וקרינן", "עבד", "הוה", "אמינא", "עד", "דעבד", "בה", "איהו"]
def context30ap11 : List String := ["השתא", "דכתיב", "עבד", "וקרינן", "עובד", "בעינן", "עובד", "דומיא", "דעבד", "מה", "עבד", "דניחא", "ליה", "אף", "עובד", "דניחא", "ליה:"]
def disqualifies (direct welcome byInterest : Bool) := if byInterest then welcome else direct
def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((context30ap10.drop 2).take 3 = ["דאמר", "רב", "פפא"]) else
  false

theorem textualCase (rule : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 6).take 8 = ["שכן", "עליה", "עוף", "כשירה", "עלה", "עליה", "זכר", "פסולה"]) ∧
    (((context30ap11.drop 9).take 8 = ["מה", "עבד", "דניחא", "ליה", "אף", "עובד", "דניחא", "ליה:"]) ∧ (disqualifies false false rule ≠ disqualifies false true rule ↔ rule = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases rule <;> decide

theorem consequence (welcome : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 14).take 2 = ["מאי", "טעמא"]) ∧
    (((context30ap11.drop 9).take 8 = ["מה", "עבד", "דניחא", "ליה", "אף", "עובד", "דניחא", "ליה:"]) ∧ (disqualifies false welcome true ≠ true ↔ welcome = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases welcome <;> decide

end Talmud.TheBirdAndTheOwnersInterest
