import VerifiedTalmud.Catalog
/-! 55a:20–21. The first flag says the sinner has children, the second that he buries them. If he has children he buries them; if not, he goes childless. The flags record that children born before the sin are covered and that those born after it are. One verse alone would cover only one period. -/
namespace Talmud.ChildlessAndDyingChildless
open Catalog

def paragraph20 : List String := ["דודתו", "דכתב", "בה", "רחמנא", "ערירים", "יהיו", "ל\"ל", "לכדרבה", "דרבה", "רמי", "כתיב", "(ויקרא", "כ,", "כא)", "ערירים", "יהיו", "וכתיב", "(ויקרא", "כ,", "כ)", "ערירים", "ימותו", "הא", "כיצד", "יש", "לו", "בנים", "קוברן", "אין", "לו", "בנים", "הולך", "ערירי"]
def paragraph21 : List String := ["ואיצטריך", "למכתב", "ערירים", "יהיו", "ואיצטריך", "למכתב", "ערירים", "ימותו", "דאי", "כתב", "רחמנא", "ערירים", "יהיו", "ה\"א", "עד", "חטאיה", "אבל", "מחטאיה", "ואילך", "לא", "כתב", "רחמנא", "ערירים", "ימותו", "ואי", "כתב", "רחמנא", "ערירים", "ימותו", "ה\"א", "מחטאיה", "ואילך", "אבל", "מעיקרא", "לא", "צריכא:"]

def words : List String := paragraph20 ++ paragraph21
abbrev childless (hasChildren buries : Bool) := !hasChildren || buries
abbrev bothVerses (beforeSin afterSin : Bool) := beforeSin && afterSin

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 8).take 2 = ["דרבה", "רמי"]) else
  false

theorem textualCase (h b : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 24).take 9 = ["יש", "לו", "בנים", "קוברן", "אין", "לו", "בנים", "הולך", "ערירי"]) ∧
    (childless h b = true ↔ h = false ∨ b = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases b <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 33).take 8 = ["ואיצטריך", "למכתב", "ערירים", "יהיו", "ואיצטריך", "למכתב", "ערירים", "ימותו"]) ∧
    (bothVerses a b = true ↔ a = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.ChildlessAndDyingChildless
