import VerifiedTalmud.Catalog
/-! 86a:15. The first flag marks the Rabbis’ view, the second an unsupervised slaughter by those unfit. The Rabbis rule stringently throughout. The first flag marks Rabbi Meir’s view, the second that he is lenient elsewhere about such a slaughter. Then his stringency here needs a reason. -/
namespace Talmud.RabbisStringentAndRabbiMeirsReason
open Catalog

def words : List String := ["בשלמא", "רבנן", "לחומרא", "אלא", "רבי", "מאיר", "מאי", "טעמא"]

abbrev rabbisForbid (rabbisView unsupervised : Bool) : Bool := rabbisView && unsupervised
abbrev needsReason (meirView lenientElsewhere : Bool) : Bool := meirView && lenientElsewhere

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 4).take 2 = ["רבי", "מאיר"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 0).take 3 = ["בשלמא", "רבנן", "לחומרא"]) ∧
    (rabbisForbid true u = u) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (l : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 3).take 5 = ["אלא", "רבי", "מאיר", "מאי", "טעמא"]) ∧
    (needsReason true l = l ∧ needsReason false l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.RabbisStringentAndRabbiMeirsReason
