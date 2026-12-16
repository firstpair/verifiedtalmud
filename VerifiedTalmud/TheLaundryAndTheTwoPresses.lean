import VerifiedTalmud.Catalog
/-! 18a:1. For white clothes delivered to a gentile launderer, the practice reported by Rabban Shimon ben Gamliel requires at least three days of lead time. The common permission covers loading the olive beam and the wine press before Shabbat. The laundry custom belongs to the preceding clause. -/
namespace Talmud.TheLaundryAndTheTwoPresses
open Catalog

def words : List String := ["השמש", "אמר", "רשב\"ג", "נוהגין", "היו", "בית", "אבא", "שהיו", "נותנין", "כלי", "לבן", "לכובס", "נכרי", "שלשה", "ימים", "קודם", "לשבת", "ושוין", "אלו", "ואלו", "שטוענין", "קורת", "בית", "הבד", "ועגולי", "הגת:"]

abbrev timely237 (days : Nat) := 3 ≤ days
abbrev presses237 := words.drop 21

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 2).take 1 = ["רשב\"ג"]) else
  false

theorem textualCase (d : Nat) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 9).take 8 = ["כלי", "לבן", "לכובס", "נכרי", "שלשה", "ימים", "קודם", "לשבת"]) ∧
    ((¬ timely237 d ∧ timely237 (d+1)) ↔ d = 2) := by
  refine ⟨by decide, ?_⟩
  unfold timely237
  omega

theorem consequence  :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 17).take 9 = ["ושוין", "אלו", "ואלו", "שטוענין", "קורת", "בית", "הבד", "ועגולי", "הגת:"]) ∧
    (presses237 = ["קורת","בית","הבד","ועגולי","הגת:"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheLaundryAndTheTwoPresses
