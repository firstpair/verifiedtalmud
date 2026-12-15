import VerifiedTalmud.Catalog
/-! 19a:3–4. The flags mark that the festive day is from the scribes and that the day is adjacent to it. Scribal rules need reinforcement, so the adjacent days are forbidden; for Torah festivals they are permitted. The flags mark that a rule is not from the Torah and that it is prophetic tradition. Rav Ashi says the fast of Gedaliah son of Ahikam is prophetic tradition, which counts as Torah and needs no reinforcement. -/
namespace Talmud.GedaliahAndTheDayBefore
open Catalog

def paragraph3 : List String := ["דתניא", "הימים", "האלה", "הכתובין", "במגילת", "תענית", "אסורין", "בין", "לפניהם", "בין", "לאחריהם", "שבתות", "וימים", "טובים", "הם", "אסורים", "לפניהן", "ולאחריהן", "מותרין", "מה", "הפרש", "בין", "זה", "לזה", "הללו", "דברי", "תורה", "ואין", "דברי", "תורה", "צריכין", "חיזוק", "הללו", "דברי", "סופרים", "ודברי", "סופרים", "צריכין", "חיזוק"]
def paragraph4 : List String := ["ותיפוק", "ליה", "דהוה", "ליה", "יום", "שלפני", "יום", "שנהרג", "בו", "גדליה", "בן", "אחיקם", "א\"ר", "אשי", "גדליה", "בן", "אחיקם", "דברי", "קבלה", "הוא", "ודברי", "קבלה", "כדברי", "תורה", "דמו"]

def words : List String := paragraph3 ++ paragraph4
abbrev adjacentForbidden (scribal adjacent : Bool) : Bool := scribal && adjacent
abbrev needsReinforcement (scribal prophetic : Bool) : Bool := scribal && !prophetic

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 52).take 1 = ["אשי"]) else
  if p = «gedaliah» then decide ((words.drop 48).take 1 = ["גדליה"]) else
  false

theorem textualCase (s a : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «gedaliah» = true ∧
     (words.drop 32).take 7 = ["הללו", "דברי", "סופרים", "ודברי", "סופרים", "צריכין", "חיזוק"]) ∧
    (adjacentForbidden s a = true ↔ s = true ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases a <;> decide

theorem consequence (s p : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «gedaliah» = true ∧
     (words.drop 59).take 5 = ["ודברי", "קבלה", "כדברי", "תורה", "דמו"]) ∧
    (needsReinforcement s p = true ↔ s = true ∧ p = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases p <;> decide

end Talmud.GedaliahAndTheDayBefore
