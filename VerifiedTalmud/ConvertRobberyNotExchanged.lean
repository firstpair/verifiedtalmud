import VerifiedTalmud.Catalog
/-! 110b:4–6. The flag records that the Torah calls the payment a guilt offering, which is not exchanged share for share. Rava resolves it himself; Rav Aḥa son of Rava teaches it as Rava’s direct statement. -/
namespace Talmud.ConvertRobberyNotExchanged
open Catalog

def paragraph4 : List String := ["בעי", "רבא", "כהנים", "מהו", "שיחלקו", "גזל", "הגר", "כנגד", "גזל", "הגר"]
def paragraph5 : List String := ["מי", "אמרינן", "אשם", "קרייה", "רחמנא", "מה", "אשם", "אין", "חולקין", "אשם", "כנגד", "אשם", "אף", "גזל", "אין", "חולקין", "גזל", "הגר", "כנגד", "גזל", "הגר", "או", "דלמא", "גזל", "הגר", "ממונא", "הוא"]
def paragraph6 : List String := ["הדר", "פשטה", "אשם", "קרייה", "רחמנא", "רב", "אחא", "בריה", "דרבא", "מתני", "לה", "בהדיא", "אמר", "רבא", "כהנים", "אין", "חולקין", "גזל", "הגר", "כנגד", "גזל", "הגר", "מ\"ט", "אשם", "קרייה", "רחמנא:"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev mayExchange (calledGuiltOffering : Bool) := !calledGuiltOffering

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 4 = ["בעי", "רבא", "כהנים", "מהו"]) else
  if p = «rav-aha-b-rava» then decide ((words.drop 42).take 5 = ["רב", "אחא", "בריה", "דרבא", "מתני"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-aha-b-rava» = true ∧
     (words.drop 15).take 7 = ["מה", "אשם", "אין", "חולקין", "אשם", "כנגד", "אשם"]) ∧
    (mayExchange g = true ↔ g = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence  :
    (inPassage «rava» = true ∧
     inPassage «rav-aha-b-rava» = true ∧
     (words.drop 37).take 5 = ["הדר", "פשטה", "אשם", "קרייה", "רחמנא"]) ∧
    (mayExchange true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ConvertRobberyNotExchanged
