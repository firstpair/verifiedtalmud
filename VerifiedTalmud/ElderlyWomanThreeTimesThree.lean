import VerifiedTalmud.Catalog
/-! 9b:3–6. Three rounds of three missed cycles each make nine before the third sighting returns her to the status of all women. The flags mark a fixed cycle and Rabbi Dosa’s view. For the Rabbis she does, for twenty-four hours; for Rabbi Dosa a fixed cycle makes her time sufficient. -/
namespace Talmud.ElderlyWomanThreeTimesThree
open Catalog

def paragraph3 : List String := ["ת\"ר", "זקנה", "שעברו", "עליה", "שלש", "עונות", "וראתה", "דיה", "שעתה", "ועוד", "עברו", "עליה", "שלש", "עונות", "וראתה", "דיה", "שעתה", "ועוד", "עברו", "עליה", "שלש", "עונות", "וראתה", "הרי", "היא", "ככל", "הנשים", "ומטמאה", "מעת", "לעת", "ומפקידה", "לפקידה"]
def paragraph4 : List String := ["ולא", "(מיבעיא)", "שכוונה", "אלא", "אפי'", "פיחתה", "(ואפילו)", "והותירה"]
def paragraph5 : List String := ["אפי'", "פיחתה", "ולא", "מבעיא", "כוונה", "אדרבה", "כי", "כוונה", "קבעה", "לה", "וסתה", "ודיה", "שעתה"]
def paragraph6 : List String := ["וכי", "תימא", "רבנן", "היא", "דפליגי", "עליה", "דרבי", "דוסא", "דאמרי", "אשה", "שיש", "לה", "וסת", "מטמאה", "מעת", "לעת", "איפכא", "מבעי", "ליה", "ולימא", "ולא", "שפיחתה", "והותירה", "אלא", "אפי'", "כוונה"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6
abbrev cyclesPassed (rounds perRound : Nat) : Nat := rounds * perRound
abbrev retroactive (fixedCycle dosaView : Bool) : Bool := !(fixedCycle && dosaView)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-dosa» then decide ((words.drop 59).take 2 = ["דרבי", "דוסא"]) else
  false

theorem textualCase (p : Nat) :
    (inPassage «rabbi-dosa» = true ∧
     (words.drop 10).take 4 = ["עברו", "עליה", "שלש", "עונות"]) ∧
    (cyclesPassed 3 p = 9 ↔ p = 3) := by
  refine ⟨by decide, ?_⟩
  unfold cyclesPassed
  omega

theorem consequence (f : Bool) :
    (inPassage «rabbi-dosa» = true ∧
     (words.drop 61).take 8 = ["דאמרי", "אשה", "שיש", "לה", "וסת", "מטמאה", "מעת", "לעת"]) ∧
    (retroactive f false = true ∧ retroactive true true = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.ElderlyWomanThreeTimesThree
