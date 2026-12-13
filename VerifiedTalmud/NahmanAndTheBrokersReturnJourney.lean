import VerifiedTalmud.Catalog
/-! 31b:4–5. Rav Naḥman answers Rava by classifying the broker’s homeward journey as outward while the offer to sell remains open. In that model, the two directions impose the same liability exactly when the broker is still selling. Compare a test based solely on geography with the test based on continued willingness to sell. They differ exactly for an active seller on the return journey. -/
namespace Talmud.NahmanAndTheBrokersReturnJourney
open Catalog

def paragraph4 : List String := ["ההוא", "ספסירא", "דשקל", "חמרא", "לזבוני", "ולא", "איזבן", "בהדי", "דהדר", "איתניס", "חמרא", "חייביה", "רב", "נחמן", "לשלומי", "איתיביה", "רבא", "לרב", "נחמן", "נאנסו", "בהליכה", "חייב", "בחזרה", "פטור"]
def paragraph5 : List String := ["אמר", "ליה", "חזרה", "דספסירא", "הולכה", "היא", "דאילו", "משכח", "לזבוני", "אפילו", "אבבא", "דביתיה", "מי", "לא", "מזבין", "ליה"]

def words : List String := paragraph4 ++ paragraph5
def exposed (returning stillSelling : Bool) := !returning || stillSelling

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 12).take 2 = ["רב", "נחמן"]) else
  if p = «rava» then decide ((words.drop 16).take 1 = ["רבא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rava» = true ∧
     (words.drop 11).take 4 = ["חייביה", "רב", "נחמן", "לשלומי"] ∧
     (words.drop 15).take 9 = ["איתיביה", "רבא", "לרב", "נחמן", "נאנסו", "בהליכה", "חייב", "בחזרה", "פטור"] ∧
     (words.drop 26).take 4 = ["חזרה", "דספסירא", "הולכה", "היא"]) ∧
    (exposed true s = exposed false s ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (r s : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rava» = true ∧
     (words.drop 33).take 7 = ["אפילו", "אבבא", "דביתיה", "מי", "לא", "מזבין", "ליה"]) ∧
    (exposed r s ≠ (!r) ↔ r = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases s <;> decide

end Talmud.NahmanAndTheBrokersReturnJourney
