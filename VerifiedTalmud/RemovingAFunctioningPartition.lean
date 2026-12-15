import VerifiedTalmud.Catalog
/-! 92b:9–10. A construction that effectively removes partitions cannot exhibit prohibition by a new effective partition under this test. The question seeks an added partition that imposes a prohibition without effectively removing the previous boundary. The cited question stops before the example. -/
namespace Talmud.RemovingAFunctioningPartition
open Catalog

def paragraph9 : List String := ["א\"ל", "התם", "סילוק", "מחיצות", "הוא"]
def paragraph10 : List String := ["אמר", "ליה", "רבא", "לאביי", "ולא", "מצינו", "מחיצה", "לאיסור", "והא", "אתמר"]

def words : List String := paragraph9 ++ paragraph10
abbrev counterexample (added removes prohibits : Bool) := added && !removes && prohibits

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 7).take 1 = ["רבא"]) else
  if p = «abaye» then decide ((words.drop 8).take 1 = ["לאביי"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 1).take 4 = ["התם", "סילוק", "מחיצות", "הוא"]) ∧
    (counterexample true true p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (r : Bool) :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 5).take 8 = ["אמר", "ליה", "רבא", "לאביי", "ולא", "מצינו", "מחיצה", "לאיסור"]) ∧
    (counterexample true r true = true ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.RemovingAFunctioningPartition
