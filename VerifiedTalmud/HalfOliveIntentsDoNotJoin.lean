import VerifiedTalmud.Catalog
/-! 65a:3–4. The flags mark an intent about the time and its coming before the intent about the place. If the time intent comes first it is piggul with karet; otherwise disqualified without karet. The Rabbis make both disqualified without karet. The model counts intents in half olive-bulks. Eating and burning do not join, so half and half leaves the offering fit; a full olive-bulk of either disqualifies. -/
namespace Talmud.HalfOliveIntentsDoNotJoin
open Catalog

def paragraph3 : List String := ["א\"ר", "יהודה", "זה", "הכלל", "אם", "מחשבת", "הזמן", "קדמה", "למחשבת", "המקום", "פיגול", "וחייבין", "עליו", "כרת", "ואם", "מחשבת", "המקום", "קדמה", "למחשבת", "הזמן", "פסול", "ואין", "בו", "כרת", "[וחכ\"א", "זה", "וזה", "פסול", "ואין", "בו", "כרת]"]
def paragraph4 : List String := ["לאכול", "כחצי", "זית", "ולהקטיר", "כחצי", "זית", "כשר", "שאין", "אכילה", "והקטרה", "מצטרפין:"]

def words : List String := paragraph3 ++ paragraph4
abbrev karet (timeIntent timeFirst : Bool) := timeIntent && timeFirst
abbrev disqualifies (eatHalves burnHalves : Nat) : Bool := decide (2 ≤ eatHalves) || decide (2 ≤ burnHalves)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 1).take 3 = ["יהודה", "זה", "הכלל"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 4).take 7 = ["אם", "מחשבת", "הזמן", "קדמה", "למחשבת", "המקום", "פיגול"]) ∧
    (karet true true = true ∧ karet t false = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 31).take 7 = ["לאכול", "כחצי", "זית", "ולהקטיר", "כחצי", "זית", "כשר"]) ∧
    (disqualifies 1 1 = false ∧ disqualifies 2 0 = true ∧ disqualifies 0 2 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HalfOliveIntentsDoNotJoin
