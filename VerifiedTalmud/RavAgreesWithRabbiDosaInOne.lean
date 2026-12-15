import VerifiedTalmud.Catalog
/-! 77b:4–5. The flags mark changing the agreed terms and reneging. Either one puts the party at a disadvantage; the first clause follows Rabbi Yehuda, and the Gemara asks whether the second brings in a reneging worker, as Rabbi Dosa holds. The flags mark Rav’s agreement with each of Rabbi Dosa’s two rulings. Rabbi Dosa states two rulings; Rav agrees with exactly one of them. -/
namespace Talmud.RavAgreesWithRabbiDosaInOne
open Catalog

def paragraph4 : List String := ["תנן", "כל", "המשנה", "ידו", "על", "התחתונה", "וכל", "החוזר", "בו", "ידו", "על", "התחתונה", "בשלמא", "כל", "המשנה", "ידו", "על", "התחתונה", "דסתם", "לן", "תנא", "כר'", "יהודה", "אלא", "כל", "החוזר", "בו", "ידו", "על", "התחתונה", "לאתויי", "מאי", "לאו", "לאתויי", "פועל", "וכר'", "דוסא"]
def paragraph5 : List String := ["אלא", "ר'", "דוסא", "תרתי", "קאמר", "ורב", "סבר", "לה", "כוותיה", "בחדא", "ופליג", "עליה", "בחדא"]

def words : List String := paragraph4 ++ paragraph5
abbrev atDisadvantage (changedTerms reneged : Bool) := changedTerms || reneged
abbrev splitAgreement (agreesOnFirst agreesOnSecond : Bool) := agreesOnFirst != agreesOnSecond

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 21).take 2 = ["כר'", "יהודה"]) else
  if p = «rabbi-dosa» then decide ((words.drop 35).take 2 = ["וכר'", "דוסא"]) else
  if p = «rav» then decide ((words.drop 42).take 1 = ["ורב"]) else
  false

theorem textualCase (c r : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-dosa» = true ∧
     inPassage «rav» = true ∧
     (words.drop 1).take 11 = ["כל", "המשנה", "ידו", "על", "התחתונה", "וכל", "החוזר", "בו", "ידו", "על", "התחתונה"]) ∧
    (atDisadvantage true r = true ∧ atDisadvantage c true = true ∧ atDisadvantage false false = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases r <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-dosa» = true ∧
     inPassage «rav» = true ∧
     (words.drop 42).take 8 = ["ורב", "סבר", "לה", "כוותיה", "בחדא", "ופליג", "עליה", "בחדא"]) ∧
    (splitAgreement true false = true ∧ splitAgreement false true = true ∧ splitAgreement a a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.RavAgreesWithRabbiDosaInOne
