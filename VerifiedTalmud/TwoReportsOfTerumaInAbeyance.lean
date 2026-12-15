import VerifiedTalmud.Catalog
/-! 20b:11. Limit the comparison to passive causation and direct action in the cited case of uncertain impurity. Model the joint burning permitted in Rabbi Shimon’s report as the direct case, keeping passive causation available in both accounts. -/
namespace Talmud.TwoReportsOfTerumaInAbeyance
open Catalog

def words : List String := ["גרמא", "אין", "בידים", "לא", "ומשני", "הא", "רבי", "שמעון", "אליבא", "דר'", "יהושע", "הא", "ר'", "יוסי", "אליבא", "דר'", "יהושע"]

abbrev transmitters := [(«shimon-bar-yochai», «rabbi-yehoshua-b-hananyah»), («rabbi-yose-b-chalafta», «rabbi-yehoshua-b-hananyah»)]
abbrev permitsRoute (jointBurnReport direct : Bool) := !direct || jointBurnReport

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 6).take 2 = ["רבי", "שמעון"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 9).take 2 = ["דר'", "יהושע"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 12).take 2 = ["ר'", "יוסי"]) else
  false

theorem textualCase  :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 0).take 4 = ["גרמא", "אין", "בידים", "לא"]) ∧
    (permitsRoute false false = true ∧ permitsRoute false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 5).take 12 = ["הא", "רבי", "שמעון", "אליבא", "דר'", "יהושע", "הא", "ר'", "יוסי", "אליבא", "דר'", "יהושע"]) ∧
    ((transmitters.map Prod.snd = [«rabbi-yehoshua-b-hananyah», «rabbi-yehoshua-b-hananyah»] ∧ permitsRoute true d ≠ permitsRoute false d) ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.TwoReportsOfTerumaInAbeyance
