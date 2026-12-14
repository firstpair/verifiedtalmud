import VerifiedTalmud.Catalog
/-! 3b:13–14. A true flag means the animal has emerged into the world. A true flag means the onlooker also knows how to make a complete transfer. -/
namespace Talmud.BlemishBeforeBirth
open Catalog

def paragraph13 : List String := ["והאמר", "רב", "יהודה", "מותר", "לאדם", "להטיל", "מום", "בבכור", "קודם", "שיצא", "לאויר", "העולם", "התם", "מקדושת", "מזבח", "קא", "מפקע", "ליה", "מקדושת", "כהן", "לא", "מפקע", "ליה", "הכא", "אפי'", "מקדושת", "כהן", "קא", "מפקע", "ליה"]
def paragraph14 : List String := ["ואיבעית", "אימא", "רב", "מרי", "בר", "רחל", "ידע", "לאקנויי", "קנין", "גמור", "וחזי", "ליה", "איניש", "אחרינא", "ואזיל", "ועביד", "וסבר", "רב", "מרי", "מילתא", "הוא", "דעבד", "ואתי", "בה", "לידי", "תקלה:"]

def words : List String := paragraph13 ++ paragraph14
abbrev mayBlemish (born : Bool) := !born
abbrev mishapFeared (othersKnowFullTransfer : Bool) := !othersKnowFullTransfer

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 1).take 2 = ["רב", "יהודה"]) else
  if p = «rav-mari-b-rachel» then decide ((words.drop 33).take 3 = ["מרי", "בר", "רחל"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-mari-b-rachel» = true ∧
     (words.drop 3).take 9 = ["מותר", "לאדם", "להטיל", "מום", "בבכור", "קודם", "שיצא", "לאויר", "העולם"]) ∧
    (mayBlemish b = true ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (k : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-mari-b-rachel» = true ∧
     (words.drop 36).take 4 = ["ידע", "לאקנויי", "קנין", "גמור"]) ∧
    (mishapFeared k = true ↔ k = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.BlemishBeforeBirth
