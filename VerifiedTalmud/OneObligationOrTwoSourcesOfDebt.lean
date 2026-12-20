import VerifiedTalmud.Catalog
/-! 26a:1, 26a:2–3. The two parts of a required pair belong to one duty. Under the answer the connection matters for the fate of genuinely undivided money after death. The two obligations have separate sources even before Rav Ashi’s additional restriction on express allocation. Both lack of a shared duty and express designation exclude the communal gift route. -/
namespace Talmud.OneObligationOrTwoSourcesOfDebt
open Catalog

def paragraph1 : List String := ["שהפרישו", "מעות", "לקיניהם", "רצה", "להביא", "בהן", "חטאת", "בהמה", "יביא", "עולת", "בהמה", "יביא", "מת", "והיו", "לו", "מעות", "סתומין", "יפלו", "לנדבה"]
def paragraph2 : List String := ["תנא", "נזיר", "וחייבי", "קינין", "דדמו", "ליה", "ולאפוקי", "מהא", "דתניא", "מי", "שהיה", "מחוייב", "חטאת", "ואמר", "הרי", "עלי", "עולה", "והפריש", "מעות", "ואמר", "הרי", "אלו", "לחובתי"]
def paragraph3 : List String := ["רצה", "להביא", "בהן", "חטאת", "בהמה", "לא", "יביא", "עולת", "בהמה", "לא", "יביא", "מת", "והיו", "לו", "מעות", "סתומים", "ילכו", "לים", "המלח"]
def context25bp8 : List String := ["אמר", "מר", "הלכה", "היא", "בנזיר", "ותו", "ליכא", "והתניא", "ושאר", "חייבי", "קינין", "שבתורה"]
def context26ap4 : List String := ["אמר", "רב", "אשי", "הא", "דאמרת", "מפורשין", "לא", "לא", "תימא", "דאמר", "אלו", "לחטאתי", "ואלו", "לעולתי", "ואלו", "לשלמי", "אלא", "אפי'", "אמר", "אלו", "לחטאתי", "ולעולתי", "ולשלמי", "מפורשין", "הן"]
def words : List String := paragraph1 ++ paragraph2 ++ paragraph3

def toDonation (commonDuty genuinelyUnallocated : Bool) :=
  commonDuty && genuinelyUnallocated

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((context26ap4.drop 0).take 3 = ["אמר", "רב", "אשי"]) else
  false

theorem nest (g : Bool) :
    ((context25bp8.drop 8).take 4 = ["ושאר", "חייבי", "קינין", "שבתורה"] ∧
     (words.drop 3).take 6 = ["רצה", "להביא", "בהן", "חטאת", "בהמה", "יביא"] ∧
     (words.drop 12).take 7 = ["מת", "והיו", "לו", "מעות", "סתומין", "יפלו", "לנדבה"]) ∧
    (toDonation true g = g ∧ (toDonation true g ≠ toDonation false g ↔ g = true)) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem separate (u c : Bool) :
    (inPassage «rav-ashi» = true ∧
     (context26ap4.drop 19).take 6 = ["אלו", "לחטאתי", "ולעולתי", "ולשלמי", "מפורשין", "הן"] ∧
     (words.drop 28).take 8 = ["מי", "שהיה", "מחוייב", "חטאת", "ואמר", "הרי", "עלי", "עולה"] ∧
     (words.drop 53).take 8 = ["מת", "והיו", "לו", "מעות", "סתומים", "ילכו", "לים", "המלח"]) ∧
    (toDonation false u = false ∧ toDonation c false = false ∧ toDonation true true = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> cases c <;> decide

end Talmud.OneObligationOrTwoSourcesOfDebt
