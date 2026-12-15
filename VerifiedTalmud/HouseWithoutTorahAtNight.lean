import VerifiedTalmud.Catalog
/-! 92a:15–16. Rabbi Elazar (ben Pedat): the flag says Torah is heard there at night; without it, the fire of Gehenna consumes it. The flag says he benefits Torah scholars from his property; one who does not never sees blessing. -/
namespace Talmud.HouseWithoutTorahAtNight
open Catalog

def paragraph15 : List String := ["ואמר", "ר\"א", "כל", "בית", "שאין", "דברי", "תורה", "נשמעים", "בו", "בלילה", "אש", "אוכלתו", "שנאמר", "(איוב", "כ,", "כו)", "כל", "חשך", "טמון", "לצפוניו", "תאכלהו", "אש", "לא", "נופח", "ירע", "שריד", "באהלו", "אין", "שריד", "אלא", "ת\"ח", "שנאמר", "(יואל", "ג,", "ה)", "ובשרידים", "אשר", "ה'", "קורא"]
def paragraph16 : List String := ["ואמר", "ר'", "אלעזר", "כל", "שאינו", "מהנה", "תלמידי", "חכמים", "מנכסיו", "אינו", "רואה", "סימן", "ברכה", "לעולם", "שנאמר", "(איוב", "כ,", "כא)", "אין", "שריד", "לאכלו", "על", "כן", "לא", "יחיל", "טובו", "אין", "שריד", "אלא", "תלמידי", "חכמים", "שנאמר", "ובשרידים", "אשר", "ה'", "קורא"]

def words : List String := paragraph15 ++ paragraph16
abbrev consumed (p : Person) (torahAtNight : Bool) : Bool := p = «rabbi-elazar-b-pedat» && !torahAtNight
abbrev seesBlessing (p : Person) (benefitsScholars : Bool) : Bool := if p = «rabbi-elazar-b-pedat» then benefitsScholars else true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 40).take 2 = ["ר'", "אלעזר"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 2).take 10 = ["כל", "בית", "שאין", "דברי", "תורה", "נשמעים", "בו", "בלילה", "אש", "אוכלתו"]) ∧
    (consumed «rabbi-elazar-b-pedat» a = !a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 42).take 11 = ["כל", "שאינו", "מהנה", "תלמידי", "חכמים", "מנכסיו", "אינו", "רואה", "סימן", "ברכה", "לעולם"]) ∧
    (seesBlessing «rabbi-elazar-b-pedat» a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.HouseWithoutTorahAtNight
