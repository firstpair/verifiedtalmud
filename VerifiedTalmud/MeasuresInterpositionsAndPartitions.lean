import VerifiedTalmud.Catalog
/-! 4a:10. Measures, interpositions and partitions. The flags record a rule of each kind. Each of the three kinds is from Sinai on Rav’s statement transmitted by Rav Ḥiyya bar Ashi. -/
namespace Talmud.MeasuresInterpositionsAndPartitions
open Catalog

def words : List String := ["אמר", "ר'", "חייא", "בר", "אשי", "אמר", "רב", "שיעורין", "חציצין", "ומחיצין", "הלכה", "למשה", "מסיני"]

abbrev fromSinai (measure interposition partition : Bool) := measure || interposition || partition

def inPassage (p : Person) : Bool :=
  if p = «rav-chiya-b-ashi» then decide ((words.drop 2).take 5 = ["חייא", "בר", "אשי", "אמר", "רב"]) else
  if p = «rav» then decide ((words.drop 5).take 3 = ["אמר", "רב", "שיעורין"]) else
  false

theorem textualCase (i p : Bool) :
    (inPassage «rav-chiya-b-ashi» = true ∧
     inPassage «rav» = true ∧
     (words.drop 7).take 6 = ["שיעורין", "חציצין", "ומחיצין", "הלכה", "למשה", "מסיני"]) ∧
    (fromSinai true i p = true ∧ fromSinai false false false = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases p <;> decide

theorem consequence (m i p : Bool) :
    (inPassage «rav-chiya-b-ashi» = true ∧
     inPassage «rav» = true ∧
     (words.drop 8).take 2 = ["חציצין", "ומחיצין"]) ∧
    (fromSinai m true p = true ∧ fromSinai m i true = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases i <;> cases p <;> decide

end Talmud.MeasuresInterpositionsAndPartitions
