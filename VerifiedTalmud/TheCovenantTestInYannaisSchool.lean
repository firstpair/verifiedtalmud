import VerifiedTalmud.Catalog
/-! 23b:5. The school of Rabbi Yannai draws a parallel between principal and agent. With the principal assumed eligible, an agent outside the covenant fails this test. The accompanying explanation allows an agent within the covenant only for a matter in which the agent is included. Compare the combined test with membership alone. -/
namespace Talmud.TheCovenantTestInYannaisSchool
open Catalog

def words : List String := ["אמרי", "דבי", "ר'", "ינאי", "לא", "מה", "אתם", "בני", "ברית", "אף", "שלוחכם", "בני", "ברית"]

abbrev agent169 (covenant included : Bool) := covenant && included

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yannai» then decide ((words.drop 3).take 1 = ["ינאי"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rabbi-yannai» = true ∧
     (words.drop 0).take 4 = ["אמרי", "דבי", "ר'", "ינאי"] ∧
     (words.drop 5).take 8 = ["מה", "אתם", "בני", "ברית", "אף", "שלוחכם", "בני", "ברית"]) ∧
    (agent169 false i = false ∧ agent169 true i = i) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (c i : Bool) :
    (inPassage «rabbi-yannai» = true ∧
     (words.drop 9).take 4 = ["אף", "שלוחכם", "בני", "ברית"]) ∧
    (agent169 c i ≠ c ↔ c = true ∧ i = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases i <;> decide

end Talmud.TheCovenantTestInYannaisSchool
