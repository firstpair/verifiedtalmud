import VerifiedTalmud.Catalog
/-! 27a:2, 27a:3. Rav Shimi bar Ashi replies to Rav Pappa with separate verbs for taking and acting. In the model the owner at purchase or the priest at performance supplies the designation. Neither event is assumed to require the other. For the sin and burnt animals in Rabban Shimon ben Gamliel’s example use the two opposite sex requirements in the continuation. Holding other conditions fixed, a single animal cannot be eligible for both. -/
namespace Talmud.TwoWaysToIdentifyABird
open Catalog

def paragraph2 : List String := ["אמר", "ליה", "התם", "(ויקרא", "יב,", "ח)", "ולקח", "(ויקרא", "טו,", "ל)", "ועשה"]
def paragraph3 : List String := ["אמר", "רחמנא", "אי", "בלקיחת", "בעלים", "אי", "בעשיית", "כהן", "הכא", "נמי"]
def context26bp5 : List String := ["ור\"נ", "בר", "יצחק", "אמר", "אפי'", "נסכא", "אבל", "סואר", "של", "קורות", "לא", "א\"ל", "רב", "שימי", "בר", "אשי", "לרב", "פפא", "מאי", "טעמייהו", "דרבנן", "דאמרי", "מעות", "ולא", "בהמה", "ולא", "נסכא", "מעות", "ולא", "סוורא", "אלא", "מעתה", "מעות", "ולא", "עופות"]
def context27ap1 : List String := ["אמר", "ליה", "וליטעמיך", "הא", "דתנן", "רשב\"ג", "אומר", "הביא", "שלש", "בהמות", "ולא", "פירש", "הראויה", "לחטאת", "תקרב", "חטאת", "לעולה", "תקרב", "עולה", "לשלמים", "תקרב", "שלמים", "אמאי", "הא", "אמרת", "בהמה", "לאו", "כמפורשת", "דמיא"]
def context26bp6 : List String := ["וכי", "תימא", "ה\"נ", "אלא", "הא", "דאמר", "רב", "חסדא", "אין", "הקינין", "מתפרשות", "אלא", "אי", "בלקיחת", "בעלים", "אי", "בעשיית", "כהן"]
def context27bp1 : List String := ["מי", "מצית", "אמרת", "הדין", "דחטאת", "תקרב", "עולה", "הכא", "נקבה", "הכא", "זכר"]
def words : List String := paragraph2 ++ paragraph3

def assigned (atPurchase atService : Bool) := atPurchase || atService
def fit (female requiredFemale : Bool) := female == requiredFemale

def inPassage (p : Person) : Bool :=
  if p = «rav-shimi-b-ashi» then decide ((context26bp5.drop 12).take 4 = ["רב", "שימי", "בר", "אשי"]) else
  if p = «rav-pappa» then decide ((context26bp5.drop 16).take 2 = ["לרב", "פפא"]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((context27ap1.drop 5).take 2 = ["רשב\"ג", "אומר"]) else
  false

theorem verbs (p s : Bool) :
    (inPassage «rav-shimi-b-ashi» = true ∧
     inPassage «rav-pappa» = true ∧
     (context26bp6.drop 12).take 6 = ["אי", "בלקיחת", "בעלים", "אי", "בעשיית", "כהן"] ∧
     (words.drop 6).take 1 = ["ולקח"] ∧
     (words.drop 10).take 1 = ["ועשה"]) ∧
    (assigned p s = false ↔ p = false ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases s <;> decide

theorem animals (f : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (context27bp1.drop 7).take 4 = ["הכא", "נקבה", "הכא", "זכר"] ∧
     (words.drop 13).take 8 = ["אי", "בלקיחת", "בעלים", "אי", "בעשיית", "כהן", "הכא", "נמי"]) ∧
    (fit f true = !fit f false ∧ (fit f true && fit f false) = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.TwoWaysToIdentifyABird
