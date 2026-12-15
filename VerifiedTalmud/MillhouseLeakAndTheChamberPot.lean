import VerifiedTalmud.Catalog
/-! 36b:4–5. The flags mark that the item is treated like a chamber pot and that it is repulsive to him. Rabbah says to bring his bed there so that the leaking water becomes like a chamber pot, which may be removed. Rabbah is Abaye’s teacher Rabbah bar Naḥmani. The flags mark that we follow Rabbah and that the chamber pot is created deliberately. Abaye asks whether one may create such a situation at the outset; when the millhouse then collapsed, he said it served him right for transgressing the Master’s word. -/
namespace Talmud.MillhouseLeakAndTheChamberPot
open Catalog

def paragraph4 : List String := ["בי", "רחיא", "דאביי", "דלוף", "אתא", "לקמיה", "דרבה", "אמר", "ליה", "זיל", "עייליה", "לפוריך", "להתם", "דלהוי", "כגרף", "של", "רעי", "ואפקיה"]
def paragraph5 : List String := ["יתיב", "אביי", "וקא", "קשיא", "ליה", "וכי", "עושין", "גרף", "של", "רעי", "לכתחלה", "אדהכי", "נפל", "בי", "רחיא", "דאביי", "אמר", "תיתי", "לי", "דעברי", "אדמר"]

def words : List String := paragraph4 ++ paragraph5
abbrev mayRemove (likeChamberPot repulsive : Bool) : Bool := likeChamberPot && repulsive
abbrev mayCreateInitially (rabbahView deliberate : Bool) : Bool := rabbahView || !deliberate

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 2).take 1 = ["דאביי"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 6).take 1 = ["דרבה"]) else
  false

theorem textualCase (c r : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 9).take 9 = ["זיל", "עייליה", "לפוריך", "להתם", "דלהוי", "כגרף", "של", "רעי", "ואפקיה"]) ∧
    (mayRemove c r = true ↔ c = true ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases r <;> decide

theorem consequence (r d : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 23).take 6 = ["וכי", "עושין", "גרף", "של", "רעי", "לכתחלה"]) ∧
    (mayCreateInitially r d = false ↔ r = false ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases d <;> decide

end Talmud.MillhouseLeakAndTheChamberPot
