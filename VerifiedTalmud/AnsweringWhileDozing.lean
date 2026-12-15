import VerifiedTalmud.Catalog
/-! 63a:4. For a person who answers, distinguish giving a reasoned response from recall when prompted. This is the textual profile only. Compare the two recall outcomes while leaving the other observations unchanged. -/
namespace Talmud.AnsweringWhileDozing
open Catalog

def words : List String := ["היכי", "דמי", "מתנמנם", "אמר", "רב", "אשי", "נים", "ולא", "נים", "תיר", "ולא", "תיר", "דקרו", "ליה", "ועני", "ולא", "ידע", "לאהדורי", "סברא", "וכי", "מדכרו", "ליה", "מדכר"]

abbrev dozing (answers reasons recalls : Bool) := answers && !reasons && recalls

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 4).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase (r c : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 3).take 9 = ["אמר", "רב", "אשי", "נים", "ולא", "נים", "תיר", "ולא", "תיר"] ∧
     (words.drop 12).take 7 = ["דקרו", "ליה", "ועני", "ולא", "ידע", "לאהדורי", "סברא"]) ∧
    (dozing true r c = true ↔ r = false ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases c <;> decide

theorem consequence (a r : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 19).take 4 = ["וכי", "מדכרו", "ליה", "מדכר"]) ∧
    (dozing a r true ≠ dozing a r false ↔ a = true ∧ r = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases r <;> decide

end Talmud.AnsweringWhileDozing
