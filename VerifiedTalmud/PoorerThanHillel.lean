import VerifiedTalmud.Catalog
/-! 35b:6. The first flag says the man was poor, the second that he was poorer than Hillel. The heavenly court rejects the plea of poverty unless he was poorer than Hillel. Hillel studied Torah though he earned half a tarpeik a day; a man not poorer than he has no excuse, poor or not. -/
namespace Talmud.PoorerThanHillel
open Catalog

def words : List String := ["ת\"ר", "עני", "ועשיר", "ורשע", "באין", "לדין", "לעני", "אומרים", "לו", "מפני", "מה", "לא", "עסקת", "בתורה", "אם", "אומר", "עני", "הייתי", "וטרוד", "במזונותי", "אומרים", "לו", "כלום", "עני", "היית", "יותר", "מהלל"]

abbrev excuseAccepted (poor poorerThanHillel : Bool) : Bool := poor && poorerThanHillel

def inPassage (p : Person) : Bool :=
  if p = «hillel» then decide ((words.drop 25).take 2 = ["יותר", "מהלל"]) else
  false

theorem textualCase  :
    (inPassage «hillel» = true ∧
     (words.drop 16).take 4 = ["עני", "הייתי", "וטרוד", "במזונותי"]) ∧
    (excuseAccepted true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Bool) :
    (inPassage «hillel» = true ∧
     (words.drop 22).take 5 = ["כלום", "עני", "היית", "יותר", "מהלל"]) ∧
    (excuseAccepted p false = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.PoorerThanHillel
