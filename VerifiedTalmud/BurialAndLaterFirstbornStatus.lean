import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 21b:9–10. For the expelled mass combine Eliezer ben Yaakov’s burial and future exemption with Ḥiyya’s two negative rulings on impurity. Test a proposed equivalence of burial with impurity by either route. Fix burial and exemption as in the Mishnah. The challenge invokes the negative answers for both contact and carrying. Leave the response to the challenge for the ensuing discussion. -/
namespace Talmud.BurialAndLaterFirstbornStatus
open Catalog

def paragraph9 : List String := ["מתני׳", "רבי", "אליעזר", "בן", "יעקב", "אומר", "בהמה", "גסה", "ששפעה", "חררת", "דם", "הרי", "זו", "תקבר", "ופטורה", "מן", "הבכורה:"]
def paragraph10 : List String := ["גמ׳", "תני", "רבי", "חייא", "אינה", "מטמאה", "לא", "במגע", "ולא", "במשא", "ומאחר", "דאינה", "מטמאה", "לא", "במגע", "ולא", "במשא", "אמאי", "תקבר"]
def words : List String := paragraph9 ++ paragraph10

def record (burial later contact carrying : Bool) :=
  burial && !later && !contact && !carrying

def inPassage (p : Person) : Bool :=
  if p = «eliezer-ben-yaakov-bekhorot» then decide ((words.drop 1).take 4 = ["רבי", "אליעזר", "בן", "יעקב"]) else
  if p = «rabbi-chiyya» then decide ((words.drop 18).take 3 = ["תני", "רבי", "חייא"]) else
  false

theorem separateQuestions (b l c k : Bool) :
    (inPassage «eliezer-ben-yaakov-bekhorot» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 1).take 16 = ["רבי", "אליעזר", "בן", "יעקב", "אומר", "בהמה", "גסה", "ששפעה", "חררת", "דם", "הרי", "זו", "תקבר", "ופטורה", "מן", "הבכורה:"] ∧
     (words.drop 18).take 9 = ["תני", "רבי", "חייא", "אינה", "מטמאה", "לא", "במגע", "ולא", "במשא"]) ∧
    (record b l c k = true → b ≠ (c || k)) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases l <;> cases c <;> cases k <;> decide

theorem twoRoutes (c k : Bool) :
    (inPassage «eliezer-ben-yaakov-bekhorot» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 11).take 6 = ["הרי", "זו", "תקבר", "ופטורה", "מן", "הבכורה:"] ∧
     (words.drop 27).take 9 = ["ומאחר", "דאינה", "מטמאה", "לא", "במגע", "ולא", "במשא", "אמאי", "תקבר"]) ∧
    (record true false c k = true ↔ c = false ∧ k = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases k <;> decide

end Talmud.BurialAndLaterFirstbornStatus
