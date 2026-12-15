import VerifiedTalmud.Catalog
/-! 92a:10. The first flag marks workers he hired himself, the second that anyone may come and eat. Rav Ashi suggested the baraita speaks of people who work for their meal; he was told that an owner does not want everyone to come and eat. Rav Kahana, who answered him, is left unnamed (several catalog entries). The flags are as above. He prefers to hire laborers to harvest his orchard, and they may eat. -/
namespace Talmud.LaborersRatherThanEveryone
open Catalog

def words : List String := ["אמר", "רב", "אשי", "אמריתה", "לשמעתא", "קמיה", "דרב", "כהנא", "דלמא", "בעושין", "בסעודתם", "דעבדו", "ואכלו", "אמר", "לי", "אפילו", "הכי", "ניחא", "ליה", "לאיניש", "לאוגר", "אגורי", "וניקטפיה", "לפרדיסיה", "ולא", "ניתו", "כולי", "עלמא", "ואכלו", "ליה"]

abbrev ownerConsents (hiredByHim strangersEat : Bool) : Bool := hiredByHim && !strangersEat

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 0).take 3 = ["אמר", "רב", "אשי"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 24).take 6 = ["ולא", "ניתו", "כולי", "עלמא", "ואכלו", "ליה"]) ∧
    (ownerConsents h true = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 17).take 5 = ["ניחא", "ליה", "לאיניש", "לאוגר", "אגורי"]) ∧
    (ownerConsents true false = true ∧ ownerConsents false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.LaborersRatherThanEveryone
