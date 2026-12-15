import VerifiedTalmud.Catalog
/-! 12b:5–6. The flags mark that the flax was combed into bundles and that it is a stalk still in its natural state. Combed bundles are unfit roofing; natural stalks are fit. The flags mark the second reading (soaked but not crushed flax is also hoshen) and that the flax was crushed. Under the first reading only crushed flax is hoshen; under the second, soaked flax is too. The question is left open. -/
namespace Talmud.HoshenOfFlaxUnresolved
open Catalog

def paragraph5 : List String := ["אמר", "רבה", "בר", "בר", "חנה", "א\"ר", "יוחנן", "סככה", "באניצי", "פשתן", "פסולה", "בהוצני", "פשתן", "כשרה", "והושני", "פשתן", "איני", "יודע", "מהו"]
def paragraph6 : List String := ["והושני", "עצמן", "איני", "יודע", "מה", "נפשך", "אי", "דייק", "ולא", "נפיץ", "הושני", "קרי", "ליה", "אבל", "תרי", "ולא", "דייק", "הוצני", "קרי", "ליה", "או", "דלמא", "תרי", "ולא", "דייק", "נמי", "הושני", "קרי", "ליה"]

def words : List String := paragraph5 ++ paragraph6
abbrev fitFlax (combed naturalStalk : Bool) : Bool := !combed && naturalStalk
abbrev calledHoshen (secondReading crushed : Bool) : Bool := crushed || secondReading

def inPassage (p : Person) : Bool :=
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 1).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 6).take 1 = ["יוחנן"]) else
  false

theorem textualCase (c s : Bool) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 8).take 6 = ["באניצי", "פשתן", "פסולה", "בהוצני", "פשתן", "כשרה"]) ∧
    (fitFlax c s = true ↔ c = false ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases s <;> decide

theorem consequence (s c : Bool) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 39).take 9 = ["או", "דלמא", "תרי", "ולא", "דייק", "נמי", "הושני", "קרי", "ליה"]) ∧
    (calledHoshen s c = false ↔ s = false ∧ c = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases c <;> decide

end Talmud.HoshenOfFlaxUnresolved
