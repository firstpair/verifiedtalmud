import VerifiedTalmud.Catalog
/-! 28b:9–10. The number counts the kindnesses done to him in return: one who eulogizes will be eulogized, one who buries will be buried. Rabbi Meir is named as ר"מ. The first flag says the person raises himself up, the second that he chooses a place among the lowly. Following Proverbs 25:7, he who does not raise himself will be raised by others. -/
namespace Talmud.WhoEulogizesWillBeEulogized
open Catalog

def paragraph9 : List String := ["תניא", "היה", "ר\"מ", "אומר", "(קהלת", "ז,", "ב)", "טוב", "ללכת", "אל", "בית", "אבל", "וגו'", "עד", "והחי", "יתן", "אל", "לבו", "דברים", "של", "מיתה", "דיספד", "יספדוניה", "דיקבר", "יקברוניה", "דיטען", "יטענוניה", "דידל", "ידלוניה"]
def paragraph10 : List String := ["ואיכא", "דאמרי", "דלא", "ידל", "ידלוניה", "דכתיב", "(משלי", "כה,", "ז)", "כי", "טוב", "אמר", "לך", "עלה", "הנה", "וגו'"]

def words : List String := paragraph9 ++ paragraph10
abbrev returned (eulogizes buries : Bool) : Nat := (if eulogizes then 1 else 0) + (if buries then 1 else 0)
abbrev raised (exaltsSelf choosesLowly : Bool) : Bool := !exaltsSelf && choosesLowly

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 1).take 3 = ["היה", "ר\"מ", "אומר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 21).take 4 = ["דיספד", "יספדוניה", "דיקבר", "יקברוניה"]) ∧
    (returned true true = 2 ∧ returned true false = 1 ∧ returned false false = 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (e c : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 31).take 3 = ["דלא", "ידל", "ידלוניה"]) ∧
    (raised e c = true ↔ e = false ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases c <;> decide

end Talmud.WhoEulogizesWillBeEulogized
