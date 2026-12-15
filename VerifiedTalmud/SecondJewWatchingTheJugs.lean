import VerifiedTalmud.Catalog
/-! 33a:8–9. The flags mark that a Jew pours the wine and that another Jew stands over him. After the gentile pitched and prepared the jugs, a Jew pours and another watches, and there is no concern. While the pourer is busy, the gentile might libate without his noticing, so a watcher is required. -/
namespace Talmud.SecondJewWatchingTheJugs
open Catalog

def paragraph8 : List String := ["וכי", "מאחר", "דעובד", "כוכבים", "נותן", "לתוכן", "יין", "כי", "ישראל", "עומד", "[על]", "גביו", "מאי", "הוי", "אמר", "רב", "פפא", "ה\"ק", "עובד", "כוכבים", "ריבבן", "ועיבדן", "וישראל", "נותן", "לתוכן", "יין", "וישראל", "אחר", "עומד", "על", "גביו", "ואינו", "חושש"]
def paragraph9 : List String := ["ומאחר", "דישראל", "נותן", "לתוכן", "יין", "ישראל", "אחר", "עומד", "על", "גביו", "למה", "לי", "דלמא", "אגב", "טירדיה", "מנסך", "ולאו", "אדעתיה"]

def words : List String := paragraph8 ++ paragraph9
abbrev permitted (jewPours watcher : Bool) : Bool := jewPours && watcher

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 16).take 1 = ["פפא"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 22).take 9 = ["וישראל", "נותן", "לתוכן", "יין", "וישראל", "אחר", "עומד", "על", "גביו"]) ∧
    (permitted true true = true ∧ permitted false w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (p : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 45).take 6 = ["דלמא", "אגב", "טירדיה", "מנסך", "ולאו", "אדעתיה"]) ∧
    (permitted true false = false ∧ permitted p true = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.SecondJewWatchingTheJugs
