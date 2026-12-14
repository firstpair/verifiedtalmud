import VerifiedTalmud.Catalog
/-! 23a:16. The flags record knowing one’s fellow signatory, fellow judge and fellow diner. The practice fails as a whole if any one of the three conditions fails. -/
namespace Talmud.JerusalemCompanions
open Catalog

def words : List String := ["גופא", "אמר", "רב", "יהודה", "אמר", "רב", "אין", "העדים", "חותמין", "על", "השטר", "כו'", "תניא", "נמי", "הכי", "כך", "היו", "נקיי", "הדעת", "שבירושלים", "עושין", "לא", "היו", "חותמין", "על", "השטר", "אלא", "א\"כ", "יודעין", "מי", "חותם", "עמהן", "ולא", "היו", "יושבין", "בדין", "אלא", "א\"כ", "יודעין", "מי", "יושב", "עמהן", "ולא", "היו", "נכנסין", "בסעודה", "אלא", "אם", "כן", "יודעין", "מי", "מיסב", "עמהן:"]

abbrev allThree (a b c : Bool) := a && b && c

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 2).take 2 = ["רב", "יהודה"]) else
  if p = «rav» then decide ((words.drop 4).take 3 = ["אמר", "רב", "אין"]) else
  false

theorem textualCase (a b c : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 21).take 5 = ["לא", "היו", "חותמין", "על", "השטר"] ∧
     (words.drop 28).take 4 = ["יודעין", "מי", "חותם", "עמהן"]) ∧
    (allThree a b c = true ↔ a = true ∧ b = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases c <;> decide

theorem consequence (a b c : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 32).take 4 = ["ולא", "היו", "יושבין", "בדין"] ∧
     (words.drop 42).take 4 = ["ולא", "היו", "נכנסין", "בסעודה"]) ∧
    (allThree a b c = false ↔ a = false ∨ b = false ∨ c = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases c <;> decide

end Talmud.JerusalemCompanions
