import VerifiedTalmud.Catalog
/-! 13a:10–11. The flag marks stalks of grain. The dispute concerns stalks; legumes, everyone agrees, were never subject to teruma at that stage. The first flag marks fenugreek, the second the great teruma. The baraita speaks of produce untithed for the teruma of the tithe, not for the great teruma. -/
namespace Talmud.StalksOrLegumesAndTheTithe
open Catalog

def paragraph10 : List String := ["איכא", "דאמרי", "אמר", "אביי", "מחלוקת", "בשבלין", "אבל", "בקטניות", "דברי", "הכל", "אסורייתא", "לא", "טבלא", "מיתיבי", "מי", "שהיו", "לו", "חבילי", "תלתן", "של", "טבל", "הרי", "זה", "כותש", "ומחשב", "כמה", "זרע", "יש", "בהן", "ומפריש", "על", "הזרע", "ואינו", "מפריש", "על", "העץ", "מאי", "לאו", "טבל", "טבול", "של", "תרומה"]
def paragraph11 : List String := ["לא", "טבל", "טבול", "של", "תרומת", "מעשר"]

def words : List String := paragraph10 ++ paragraph11
abbrev disputed (stalks : Bool) : Bool := stalks
abbrev separateOnSeed (fenugreek teruma : Bool) : Bool := fenugreek && !teruma

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 2).take 2 = ["אמר", "אביי"]) else
  false

theorem textualCase (x : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 4).take 9 = ["מחלוקת", "בשבלין", "אבל", "בקטניות", "דברי", "הכל", "אסורייתא", "לא", "טבלא"]) ∧
    (disputed true = true ∧ disputed false = false) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (f : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 42).take 6 = ["לא", "טבל", "טבול", "של", "תרומת", "מעשר"]) ∧
    (separateOnSeed true false = true ∧ separateOnSeed f true = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.StalksOrLegumesAndTheTithe
