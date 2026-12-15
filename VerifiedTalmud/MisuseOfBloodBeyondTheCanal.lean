import VerifiedTalmud.Catalog
/-! 11a:13. Fix the sacrificial blood after emergence through the canal as specified in the aligned explanation. Limit the alternatives to the three positions named in this baraita. -/
namespace Talmud.MisuseOfBloodBeyondTheCanal
open Catalog

def words : List String := ["גמ׳", "ת\"ר", "מועלין", "בדמים", "דברי", "ר'", "מאיר", "ור\"ש", "וחכ\"א", "אין", "מועלין"]

inductive Voice where | meir | shimon | sages deriving DecidableEq
abbrev liable (v : Voice) := v ∈ [Voice.meir, .shimon]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 5).take 2 = ["ר'", "מאיר"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 7).take 1 = ["ור\"ש"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-meir» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 2).take 6 = ["מועלין", "בדמים", "דברי", "ר'", "מאיר", "ור\"ש"]) ∧
    (liable .meir ∧ liable .shimon) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (v : Voice) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 8).take 3 = ["וחכ\"א", "אין", "מועלין"]) ∧
    (¬ liable v ↔ v = .sages) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.MisuseOfBloodBeyondTheCanal
