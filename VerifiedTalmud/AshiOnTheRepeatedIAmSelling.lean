import VerifiedTalmud.Catalog
/-! 104a:4–9. The flag marks an unqualified sale. Otherwise why repeat “I am selling you”? So an unqualified sale is approximate too. The first flag marks a surplus of nine kav, the second that it lies in a large valley. Even there, he returns the land. -/
namespace Talmud.AshiOnTheRepeatedIAmSelling
open Catalog

def paragraph4 : List String := ["מתקיף", "לה", "רב", "אשי", "א\"כ", "אני", "מוכר", "לך", "אני", "מוכר", "לך", "למה", "לי", "אלא", "לאו", "שמע", "מינה", "סתמא", "נמי", "כהן", "חסר", "הן", "יתר", "דמי", "שמע", "מינה:"]
def paragraph5 : List String := ["מהו", "מחזיר", "לו", "מעות", "וכו':", "ליפות", "כחו", "של", "מוכר", "אמרי'", "ליפות", "כחו", "של", "לוקח", "לא", "אמרינן"]
def paragraph6 : List String := ["והתניא", "פיחת", "שבעת", "קבין", "ומחצה", "לכור", "או", "הותיר", "שבעת", "קבין", "ומחצה", "לכור", "הגיעו", "יותר", "מכאן", "כופין", "את", "המוכר", "למכור", "ואת", "הלוקח", "ליקח"]
def paragraph7 : List String := ["התם", "כגון", "דהוה", "יקירא", "מעיקרא", "וזל", "השתא", "דאמרינן", "ליה", "אי", "ארעא", "יהבת", "לי", "הב", "לי", "כזולא", "דהשתא"]
def paragraph8 : List String := ["והתניא", "כשהוא", "נותן", "לו", "נותן", "לו", "כשער", "שלקח", "ממנו", "התם", "כגון", "דהוה", "זולא", "מעיקרא", "ויקרא", "לה", "השתא:"]
def paragraph9 : List String := ["שאם", "שייר", "בשדה", "בית", "ט'", "קבין", "וכו':", "אמר", "רב", "הונא", "ט'", "קבין", "שאמרו", "ואפי'", "בבקעה", "גדולה"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9
abbrev approximate (unqualified : Bool) : Bool := true
abbrev returnsLand (nineKav largeValley : Bool) : Bool := nineKav

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 0).take 4 = ["מתקיף", "לה", "רב", "אשי"]) else
  if p = «rav-huna» then decide ((words.drop 105).take 3 = ["אמר", "רב", "הונא"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 4).take 9 = ["א\"כ", "אני", "מוכר", "לך", "אני", "מוכר", "לך", "למה", "לי"]) ∧
    (approximate u = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (v : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 108).take 6 = ["ט'", "קבין", "שאמרו", "ואפי'", "בבקעה", "גדולה"]) ∧
    (returnsLand true v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.AshiOnTheRepeatedIAmSelling
