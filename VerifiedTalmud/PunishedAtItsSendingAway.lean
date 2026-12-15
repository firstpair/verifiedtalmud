import VerifiedTalmud.Catalog
/-! 9a:7. First flag: the nation deserves punishment; second: the time of its sending into exile has come. The same flags: “In full measure, when You send her away”. Without guilt there is no punishment at any time. -/
namespace Talmud.PunishedAtItsSendingAway
open Catalog

def words : List String := ["לכדרב", "חיננא", "בר", "פפא", "דא\"ר", "חיננא", "בר", "פפא", "אין", "הקב\"ה", "נפרע", "מן", "האומה", "עד", "שעת", "שילוחה", "שנאמר", "בסאסאה", "בשלחה", "וגו'"]

abbrev punishedNow (deserving timeOfExile : Bool) : Bool := deserving && timeOfExile

def inPassage (p : Person) : Bool :=
  if p = «rebbi-hananiah-b-pappus» then decide ((words.drop 1).take 1 = ["חיננא"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rebbi-hananiah-b-pappus» = true ∧
     (words.drop 8).take 8 = ["אין", "הקב\"ה", "נפרע", "מן", "האומה", "עד", "שעת", "שילוחה"]) ∧
    (punishedNow true true = true ∧ punishedNow true false = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d : Bool) :
    (inPassage «rebbi-hananiah-b-pappus» = true ∧
     (words.drop 17).take 2 = ["בסאסאה", "בשלחה"]) ∧
    (punishedNow false d = false ∧ punishedNow d true = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.PunishedAtItsSendingAway
