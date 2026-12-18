import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 26a:13–14. Take one handbreadth as the measure of each of the five listed items. The list names five items. The discussion takes them in order. -/
namespace Talmud.FiveHandbreadthMeasures
open Catalog

def paragraph13 : List String := ["תניא", "רבי", "אושעיא", "זעירא", "דמן", "חבריא", "חמשה", "שיעורן", "טפח", "ואלו", "הן", "שליא", "שופר", "שדרה", "דופן", "סוכה", "והאזוב"]
def paragraph14 : List String := ["שליא", "הא", "דאמרן", "שופר", "דתניא", "כמה", "יהא", "שיעור", "שופר", "פירש", "רבי", "שמעון", "בן", "גמליאל", "כדי", "שיאחזנו", "בידו", "ויראה", "לכאן", "ולכאן", "טפח"]

def words : List String := paragraph13 ++ paragraph14



def participant (p : Person) : Bool :=
  if p = «oshaya-zeira-of-havraya» then decide ((paragraph13.drop 1).take 5 = ["רבי", "אושעיא", "זעירא", "דמן", "חבריא"]) else
  false

theorem textualCase (k t : Nat) :
    (participant «oshaya-zeira-of-havraya» = true) ∧
    (((words.drop 6).take 3 = ["חמשה", "שיעורן", "טפח"]) ∧
    (k = 5 → t = k * 1 → t = 5)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (k : Nat) :
    (participant «oshaya-zeira-of-havraya» = true) ∧
    (((words.drop 11).take 6 = ["שליא", "שופר", "שדרה", "דופן", "סוכה", "והאזוב"] ∧
     (words.drop 31).take 7 = ["כדי", "שיאחזנו", "בידו", "ויראה", "לכאן", "ולכאן", "טפח"]) ∧
    (k = 5 → k - 2 = 3)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

end Talmud.FiveHandbreadthMeasures
