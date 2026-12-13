import VerifiedTalmud.Catalog
/-! 53b:13–14. Treat the two observations in Rav Ashi’s account as separate evidence. Requiring both changes a favorable first impression exactly when the second observation fails. Two cases can have the same appearance at rest but different joint evaluations. This is a limitation of one observation in the formal comparison. -/
namespace Talmud.AshiAndTheTwoConditionsOfObservation
open Catalog

def paragraph13 : List String := ["בעי", "רב", "אמי", "המסמסה", "מהו", "א\"ר", "זירא", "הא", "דבעי", "רב", "אמי", "כבר", "פירשה", "רב", "יהודה", "דאמר", "רב", "יהודה", "אמר", "רב", "בדרוסה", "עד", "שיאדים", "בשר", "כנגד", "בני", "מעיים", "נתמסמס", "הבשר", "רואין", "אותו", "כאילו", "אינו"]
def paragraph14 : List String := ["ה\"ד", "נתמסמס", "אמר", "רב", "הונא", "בריה", "דרב", "יהושע", "כל", "שהרופא", "גורדו", "ומעמידו", "על", "בשר", "חי", "אמר", "רב", "אשי", "כי", "הוינן", "בי", "רב", "כהנא", "אייתו", "קמן", "ההיא", "ריאה", "דכי", "הוו", "מיתבי", "לה", "יתבה", "שפיר", "וכי", "הוו", "מדלו", "לה", "הוה", "(תלחה", "ונפלה", "תילחי", "תילחי)", "וטריפנא", "לה", "מדרב", "הונא", "בריה", "דרב", "יהושע"]

def words : List String := paragraph13 ++ paragraph14
def intact (rest lifted : Bool) := rest && lifted

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((words.drop 1).take 2 = ["רב", "אמי"]) else
  if p = «rav-zera» then decide ((words.drop 6).take 1 = ["זירא"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 13).take 2 = ["רב", "יהודה"]) else
  if p = «rav» then decide ((words.drop 18).take 3 = ["אמר", "רב", "בדרוסה"]) else
  if p = «rav-ashi» then decide ((words.drop 49).take 2 = ["רב", "אשי"]) else
  if p = «rav-huna-b-r-yehoshua» then decide ((words.drop 36).take 5 = ["רב", "הונא", "בריה", "דרב", "יהושע"]) else
  false

theorem textualCase (r l : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 29).take 4 = ["רואין", "אותו", "כאילו", "אינו"] ∧
     (words.drop 60).take 6 = ["דכי", "הוו", "מיתבי", "לה", "יתבה", "שפיר"] ∧
     (words.drop 66).take 4 = ["וכי", "הוו", "מדלו", "לה"]) ∧
    (intact r l ≠ r ↔ r = true ∧ l = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases l <;> decide

theorem consequence  :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 11).take 4 = ["כבר", "פירשה", "רב", "יהודה"] ∧
     (words.drop 48).take 3 = ["אמר", "רב", "אשי"] ∧
     (words.drop 75).take 7 = ["וטריפנא", "לה", "מדרב", "הונא", "בריה", "דרב", "יהושע"]) ∧
    (¬ ∃ f : Bool → Bool, ∀ r l, f r = intact r l) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨f,h⟩; have e := (h true true).symm.trans (h true false); contradiction

end Talmud.AshiAndTheTwoConditionsOfObservation
