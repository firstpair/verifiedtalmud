import VerifiedTalmud.Catalog
/-! 29b:14–15. The numbers count halves of an olive-bulk. Two halves of intended eating, one outside its place and one after its time, combine to disqualify, without karet. Verdict 2 is piggul with karet, verdict 1 disqualified without karet. For Rabbi Yehuda the intention of time first makes piggul; the Rabbis rule both orders disqualified without karet. -/
namespace Talmud.PiggulByOrderOfIntentions
open Catalog

def paragraph14 : List String := ["לאכול", "כזית", "בחוץ", "כזית", "למחר", "כזית", "למחר", "כזית", "בחוץ", "כחצי", "זית", "בחוץ", "כחצי", "זית", "למחר", "כחצי", "זית", "למחר", "כחצי", "זית", "בחוץ", "פסול", "ואין", "בו", "כרת"]
def paragraph15 : List String := ["אמר", "רבי", "יהודה", "זה", "הכלל", "כל", "שמחשבת", "הזמן", "קדמה", "למחשבת", "המקום", "פגול", "וחייבין", "עליו", "כרת", "ואם", "מחשבת", "המקום", "קדמה", "למחשבת", "הזמן", "פסול", "ואין", "בו", "כרת", "וחכמים", "אומרים", "זה", "וזה", "פסול", "ואין", "בו", "כרת", "לאכול", "כחצי", "זית", "להקטיר", "כחצי", "כזית", "כשר", "שאין", "אכילה", "והקטרה", "מצטרפין:"]

def words : List String := paragraph14 ++ paragraph15
abbrev verdict (timeFirst yehudaRule : Bool) : Nat := if yehudaRule && timeFirst then 2 else 1
abbrev disqualifies (outsideHalves laterHalves : Nat) (bothEating : Bool) : Bool := bothEating && decide (2 ≤ outsideHalves + laterHalves)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 25).take 4 = ["אמר", "רבי", "יהודה", "זה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 9).take 6 = ["כחצי", "זית", "בחוץ", "כחצי", "זית", "למחר"]) ∧
    (disqualifies 1 1 true = true ∧ disqualifies 1 0 true = false ∧ disqualifies 1 1 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 30).take 10 = ["כל", "שמחשבת", "הזמן", "קדמה", "למחשבת", "המקום", "פגול", "וחייבין", "עליו", "כרת"]) ∧
    (verdict true true = 2 ∧ verdict false true = 1 ∧ verdict true false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PiggulByOrderOfIntentions
