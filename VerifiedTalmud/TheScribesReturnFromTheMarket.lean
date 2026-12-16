import VerifiedTalmud.Catalog
/-! 6a:4–5. The scribe’s trip to the market creates an opportunity for another commission. A trip alone would trigger a suspicion test even where no actual change of commission is established. Hold all other requirements fixed. Contrast the rejected suspicion with an actual change of intended recipient, which is outside the permitted example. -/
namespace Talmud.TheScribesReturnFromTheMarket
open Catalog

def paragraph4 : List String := ["אמר", "מר", "אפי'", "נכנס", "ויוצא", "כל", "היום", "כולו", "כשר", "מאן", "אילימא", "שליח", "השתא", "הוא", "בבית", "וסופר", "בעלייה", "דלא", "חזי", "ליה", "אמרת", "כשר", "נכנס", "ויוצא", "מיבעיא", "אלא", "סופר", "פשיטא", "משום", "דנכנס", "ויוצא", "נפסליניה"]
def paragraph5 : List String := ["לא", "צריכא", "דנפק", "לשוקא", "ואתא", "מהו", "דתימא", "איניש", "אחרינא", "אשכחיה", "ואמר", "ליה", "קמ\"ל:"]

def words : List String := paragraph4 ++ paragraph5
abbrev suspected168 (market changed : Bool) := market || changed
abbrev sustained168 (changed : Bool) := !changed

theorem textualCase  :
    ((words.drop 25).take 7 = ["אלא", "סופר", "פשיטא", "משום", "דנכנס", "ויוצא", "נפסליניה"] ∧
     (words.drop 32).take 5 = ["לא", "צריכא", "דנפק", "לשוקא", "ואתא"]) ∧
    (suspected168 true false = true ∧ sustained168 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m c : Bool) :
    ((words.drop 37).take 8 = ["מהו", "דתימא", "איניש", "אחרינא", "אשכחיה", "ואמר", "ליה", "קמ\"ל:"]) ∧
    ((!suspected168 m c) ≠ sustained168 c ↔ m = true ∧ c = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases c <;> decide

end Talmud.TheScribesReturnFromTheMarket
