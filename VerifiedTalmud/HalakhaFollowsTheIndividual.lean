import VerifiedTalmud.Catalog
/-! 7a:2–4. Ordinarily the halakha follows the many against an individual, so a ruling for the individual must be stated. The flags mark a ruling for an individual and a ruling already fixed by an unattributed mishna. A dispute followed by an unattributed mishna is decided by the unattributed mishna, so no statement is needed. -/
namespace Talmud.HalakhaFollowsTheIndividual
open Catalog

def paragraph2 : List String := ["אהדרינהו", "רב", "יוסף", "לאפיה", "בשלמא", "הלכה", "כרבי", "יהושע", "בן", "קרחה", "איצטריך", "ס\"ד", "אמינא", "יחיד", "ורבים", "הלכה", "כרבים", "קא", "משמע", "לן", "הלכה", "כיחיד"]
def paragraph3 : List String := ["אלא", "הלכה", "כרבי", "יהודה", "למה", "לי", "פשיטא", "דמחלוקת", "ואחר", "כך", "סתם", "הלכתא", "כסתם"]
def paragraph4 : List String := ["מחלוקת", "בבבא", "קמא", "וסתם", "בבבא", "מציעא", "דתנן", "כל", "המשנה", "ידו", "על", "התחתונה", "וכל", "החוזר", "בו", "ידו", "על", "התחתונה"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev needsStatement (followsIndividual alreadyUnattributed : Bool) : Bool := followsIndividual && !alreadyUnattributed

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 1).take 2 = ["רב", "יוסף"]) else
  if p = «rabbi-yehoshua-b-korha» then decide ((words.drop 6).take 4 = ["כרבי", "יהושע", "בן", "קרחה"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 24).take 2 = ["כרבי", "יהודה"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-yehoshua-b-korha» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 13).take 4 = ["יחיד", "ורבים", "הלכה", "כרבים"]) ∧
    (needsStatement true false = true ∧ needsStatement false a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (i a : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-yehoshua-b-korha» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 29).take 6 = ["דמחלוקת", "ואחר", "כך", "סתם", "הלכתא", "כסתם"]) ∧
    (needsStatement i true = false ∧ (needsStatement i a = true ↔ i = true ∧ a = false)) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases a <;> decide

end Talmud.HalakhaFollowsTheIndividual
