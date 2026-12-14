import VerifiedTalmud.Catalog
/-! 23b:7–8. Rabba citing Rav Sheshet: all agree a slave cannot acquire without his master; the case is money given on condition that the master has no right to it. The flags mark such a condition and Rabbi Meir’s view. Rabbi Meir: the condition is void and the master acquires; the Rabbis: the condition is effective. -/
namespace Talmud.MoneyGivenOnConditionTheMasterHasNoRight
open Catalog

def paragraph7 : List String := ["אמר", "רבה", "אמר", "רב", "ששת", "דכולי", "עלמא", "אין", "קנין", "לעבד", "בלא", "רבו", "ואין", "קנין", "לאשה", "בלא", "בעלה", "והכא", "במאי", "עסקינן", "דאקני", "ליה", "אחר", "מנה", "ואמר", "ליה", "על", "מנת", "שאין", "לרבך", "רשות", "בו"]
def paragraph8 : List String := ["ר'", "מאיר", "סבר", "כי", "אמר", "ליה", "קני", "קני", "עבד", "וקני", "רביה", "וכי", "אמר", "ליה", "על", "מנת", "לא", "כלום", "קאמר", "ליה", "ורבנן", "סברי", "כיון", "דאמר", "ליה", "על", "מנת", "אהני", "ליה", "תנאיה"]

def words : List String := paragraph7 ++ paragraph8
abbrev slaveKeeps (condition meir : Bool) := condition && !meir

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 0).take 2 = ["אמר", "רבה"]) else
  if p = «rav-sheshet» then decide ((words.drop 2).take 3 = ["אמר", "רב", "ששת"]) else
  if p = «rabbi-meir» then decide ((words.drop 32).take 3 = ["ר'", "מאיר", "סבר"]) else
  false

theorem textualCase (c m : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-sheshet» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 5).take 7 = ["דכולי", "עלמא", "אין", "קנין", "לעבד", "בלא", "רבו"]) ∧
    (slaveKeeps c m = true ↔ c = true ∧ m = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases m <;> decide

theorem consequence  :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-sheshet» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 43).take 12 = ["וכי", "אמר", "ליה", "על", "מנת", "לא", "כלום", "קאמר", "ליה", "ורבנן", "סברי", "כיון"]) ∧
    (slaveKeeps true true = false ∧ slaveKeeps true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MoneyGivenOnConditionTheMasterHasNoRight
