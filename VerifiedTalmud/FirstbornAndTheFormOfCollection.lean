import VerifiedTalmud.Catalog
/-! 43a:6–8. True represents land and false money. Use the western interpretation of the Rabbis. Follow the explanation that Rabbi Yehuda HaNasi includes both forms of recovery. -/
namespace Talmud.FirstbornAndTheFormOfCollection
open Catalog

def paragraph6 : List String := ["דאמר", "רבה", "גבו", "קרקע", "יש", "לו", "גבו", "מעות", "אין", "לו", "ור\"נ", "אמר", "גבו", "מעות", "יש", "לו", "גבו", "קרקע", "אין", "לו"]
def paragraph7 : List String := ["אמרי", "הני", "מילי", "לבני", "מערבא", "אליבא", "דרבנן"]
def paragraph8 : List String := ["כי", "קאמרי", "הכא", "כרבי:"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev doubleShare (prince rabba land : Bool) := prince || (rabba == land)

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 1).take 1 = ["רבה"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 10).take 1 = ["ור\"נ"]) else
  if p = «rabi» then decide ((words.drop 30).take 1 = ["כרבי:"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 0).take 20 = ["דאמר", "רבה", "גבו", "קרקע", "יש", "לו", "גבו", "מעות", "אין", "לו", "ור\"נ", "אמר", "גבו", "מעות", "יש", "לו", "גבו", "קרקע", "אין", "לו"] ∧
     (words.drop 25).take 2 = ["אליבא", "דרבנן"]) ∧
    (doubleShare false true l ≠ doubleShare false false l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (p r : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 27).take 4 = ["כי", "קאמרי", "הכא", "כרבי:"]) ∧
    (doubleShare p r true = doubleShare p r false ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases r <;> decide

end Talmud.FirstbornAndTheFormOfCollection
