import VerifiedTalmud.Catalog
/-! 2b:19. In Rav Pappa’s reading the scribes are practicing. Even a name match cannot supply a recipient when the text has no intended divorce. Model a recipient by the number of the couple. Allow two distinct couples to have the same displayed pair of names. A document intended for one fails the designation test for the other. As the next objection notes, that still differs from unspecified intent. -/
namespace Talmud.IdenticalNamesOnADocument
open Catalog

def words : List String := ["אלא", "מהא"]
def context2bp18 : List String := ["דילמא", "כדרב", "פפא", "דאמר", "רב", "פפא", "הכא", "בסופרים", "העשויין", "להתלמד", "עסקינן", "ולא", "איכתוב", "לשום", "כריתות", "כלל"]
def context2bp17 : List String := ["אילימא", "מהא", "דתנן", "היה", "עובר", "בשוק", "ושמע", "סופרים", "מקרין", "איש", "פלוני", "גירש", "פלונית", "ממקום", "פלוני", "ואמר", "זה", "שמי", "וזה", "שם", "אשתי", "פסול", "לגרש", "בו"]
def context3ap1 : List String := ["יתר", "על", "כן", "כתב", "לגרש", "את", "אשתו", "ונמלך", "מצאו", "בן", "עירו", "ואמר", "לו", "שמי", "כשמך", "ושם", "אשתי", "כשם", "אשתך", "פסול", "לגרש", "בו"]
def context3ap2 : List String := ["דילמא", "שאני", "התם", "דאינתיק", "ליה", "לשם", "גירושין", "דההוא"]


def designated (writtenFor : Option Nat) (recipient : Nat) := writtenFor == some recipient

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((context2bp18.drop 4).take 2 = ["רב", "פפא"]) else
  false

theorem writingPractice (i : Nat) :
    (inPassage «rav-pappa» = true ∧
     (context2bp17.drop 16).take 5 = ["זה", "שמי", "וזה", "שם", "אשתי"] ∧
     (words.drop 0).take 2 = ["אלא", "מהא"]) ∧
    (designated none i = false ∧ designated (some i) i = true) := by
  refine ⟨by decide, ?_⟩
  simp [designated]

theorem anotherCouple (labels : Nat → String × String) (i j : Nat) :
    ((context3ap1.drop 13).take 6 = ["שמי", "כשמך", "ושם", "אשתי", "כשם", "אשתך"] ∧
     (context3ap1.drop 19).take 3 = ["פסול", "לגרש", "בו"] ∧
     (context3ap2.drop 3).take 5 = ["דאינתיק", "ליה", "לשם", "גירושין", "דההוא"] ∧
     (words.drop 0).take 2 = ["אלא", "מהא"]) ∧
    (labels i = labels j → i ≠ j → designated (some i) i = true ∧ designated (some i) j = false) := by
  refine ⟨by decide, ?_⟩
  intro _ h
  simp [designated, h]

end Talmud.IdenticalNamesOnADocument
