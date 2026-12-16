import VerifiedTalmud.Catalog
/-! 16a:13. The question continues on 16b. The two possible tests for detached status look to past separation or to present attachment. Neither is selected by the question. Both tests agree for uninterrupted attachment. This explains why evidence limited to such a case leaves the dilemma open. -/
namespace Talmud.RavasQuestionAboutReattachment
open Catalog

def words : List String := ["בעי", "רבא"]

abbrev classify242 (historyControls onceDetached attachedNow : Bool) := if historyControls then onceDetached else !attachedNow

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 0).take 2 = ["בעי", "רבא"]) ∧
    (classify242 true true true ≠ classify242 false true true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (h : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 2 = ["בעי", "רבא"]) ∧
    (classify242 h false true = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.RavasQuestionAboutReattachment
