import VerifiedTalmud.Catalog
/-! 71a:2–4. First flag: he prays to the One to whom sons belong; second: he marries fittingly and conducts himself modestly. One without the other is not enough. First flag: the husband restrains himself; second: so that his wife emits seed first. For this he is given the reward of the fruit of the womb. -/
namespace Talmud.PrayerAndConductForSons
open Catalog

def paragraph2 : List String := ["אמרו", "הרבה", "עשו", "כן", "ולא", "הועילו", "אלא", "יבקש", "רחמים", "ממי", "שהבנים", "שלו", "שנאמר", "(תהלים", "קכז,", "ג)", "הנה", "נחלת", "ה'", "בנים", "שכר", "פרי", "הבטן"]
def paragraph3 : List String := ["מאי", "קא", "משמע", "לן", "דהא", "בלא", "הא", "לא", "סגי"]
def paragraph4 : List String := ["מאי", "שכר", "פרי", "הבטן", "א\"ר", "חמא", "ברבי", "חנינא", "בשכר", "שמשהין", "עצמן", "בבטן", "כדי", "שתזריע", "אשתו", "תחילה", "נותן", "לו", "הקב\"ה", "שכר", "פרי", "הבטן"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev sons (prayer conduct : Bool) : Bool := prayer && conduct
abbrev rewarded (husbandWaits wifeFirst : Bool) : Bool := husbandWaits && wifeFirst

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hama-b-r-hanina» then decide ((words.drop 37).take 1 = ["חמא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-hama-b-r-hanina» = true ∧
     (words.drop 27).take 5 = ["דהא", "בלא", "הא", "לא", "סגי"]) ∧
    (sons true false = false ∧ sons false c = false ∧ sons true true = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (w : Bool) :
    (inPassage «rabbi-hama-b-r-hanina» = true ∧
     (words.drop 40).take 4 = ["בשכר", "שמשהין", "עצמן", "בבטן"]) ∧
    (rewarded true true = true ∧ rewarded false w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.PrayerAndConductForSons
