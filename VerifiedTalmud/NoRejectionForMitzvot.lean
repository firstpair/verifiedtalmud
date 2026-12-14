import VerifiedTalmud.Catalog
/-! 47a:10–12. Rav Pappa: once the cause of the exemption is gone, the mitzva applies again. The flags mark an item once set aside and its becoming fit again. If he was in doubt, the principle is applied only to be stringent, not to be lenient; the question stands. The flags mark certainty and a stringent result. -/
namespace Talmud.NoRejectionForMitzvot
open Catalog

def paragraph10 : List String := ["וא\"ר", "פפא", "זאת", "אומרת", "אין", "דיחוי", "אצל", "מצות"]
def paragraph11 : List String := ["דרב", "פפא", "גופיה", "איבעיא", "ליה", "מפשט", "פשיטא", "ליה", "לרב", "פפא", "דאין", "דיחוי", "אצל", "מצות", "לא", "שנא", "לקולא", "ולא", "שנא", "לחומרא"]
def paragraph12 : List String := ["או", "דלמא", "ספוקי", "מספקא", "ליה", "ולחומרא", "אמרינן", "לקולא", "לא", "אמרינן", "תיקו"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev usableAgain (wasRejected reappeared : Bool) := !wasRejected || reappeared
abbrev applyNoRejection (certain stringent : Bool) := certain || stringent

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 0).take 2 = ["וא\"ר", "פפא"]) else
  false

theorem textualCase (w r : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 2).take 6 = ["זאת", "אומרת", "אין", "דיחוי", "אצל", "מצות"]) ∧
    (usableAgain w r = false ↔ w = true ∧ r = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases r <;> decide

theorem consequence (c s : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 33).take 6 = ["ולחומרא", "אמרינן", "לקולא", "לא", "אמרינן", "תיקו"]) ∧
    (applyNoRejection c s = false ↔ c = false ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases s <;> decide

end Talmud.NoRejectionForMitzvot
