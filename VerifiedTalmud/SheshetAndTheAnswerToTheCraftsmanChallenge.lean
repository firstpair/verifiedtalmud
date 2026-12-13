import VerifiedTalmud.Catalog
/-! 50b:1–2. The two occurrences of the phrase for the craftsman’s son fall on opposite sides of the boundary between challenge and reply. The challenge moves straight from the expression to the verb. The reply inserts the first-person pronoun before the verb, and Sheshet’s claim precedes the reference to Giddel. -/
namespace Talmud.SheshetAndTheAnswerToTheCraftsmanChallenge
open Catalog

def paragraph1 : List String := ["מותרות", "ישראל", "שהביא", "אבנים", "מן", "המרקוליס", "וחיפה", "בהן", "דרכים", "וסרטיאות", "אסורות", "ולית", "נגר", "ולא", "בר", "נגר", "דיפרקינה"]
def paragraph2 : List String := ["אמר", "רב", "ששת", "אנא", "לא", "נגר", "אנא", "ולא", "בר", "נגר", "אנא", "ופריקנא", "ליה", "מאי", "קושיא", "ליה", "דרב", "גידל", "בעינא", "כעין", "פנים", "וליכא"]

def words : List String := paragraph1 ++ paragraph2
def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 14).take 2).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 18).take 2 = ["רב", "ששת"]) else
  if p = «rav-giddel» then decide ((words.drop 33).take 2 = ["דרב", "גידל"]) else
  false

theorem textualCase  :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rav-giddel» = true ∧
     (words.drop 11).take 5 = ["ולית", "נגר", "ולא", "בר", "נגר"] ∧
     (words.drop 20).take 7 = ["אנא", "לא", "נגר", "אנא", "ולא", "בר", "נגר"]) ∧
    (hits.length = 2 ∧ hits.headD 0 + 2 < paragraph1.length ∧ paragraph1.length < hits.getLast?.getD 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rav-giddel» = true ∧
     (words.drop 16).take 1 = ["דיפרקינה"] ∧
     (words.drop 28).take 2 = ["ופריקנא", "ליה"] ∧
     (words.drop 30).take 5 = ["מאי", "קושיא", "ליה", "דרב", "גידל"]) ∧
    (hits.headD 0 + 2 = 16 ∧ hits.getLast?.getD 0 + 3 = 28 ∧ words[hits.getLast?.getD 0 + 2]? = ((words.drop 20).take 1).head? ∧ 28 < 33) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SheshetAndTheAnswerToTheCraftsmanChallenge
