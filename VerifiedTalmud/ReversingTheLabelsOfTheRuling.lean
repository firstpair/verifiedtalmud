import VerifiedTalmud.Catalog
/-! 96b:21. Take Rav’s attribution as the baseline. The interlocutors reverse the labels on the same substantive opinion. Only the attribution of the rule permitting return as is is varied. -/
namespace Talmud.ReversingTheLabelsOfTheRuling
open Catalog

def words : List String := ["האי", "הלכה", "כר'", "מאיר", "הלכה", "כרבנן", "מיבעי", "ליה", "הכי", "קאמר", "למאי", "דאפכיתו", "ותניתו", "הלכה", "כרבי", "מאיר"]

inductive Label where | meir | rabbis deriving DecidableEq
abbrev speaker (reversed : Bool) := if reversed then Label.meir else Label.rabbis
abbrev returnAsIs (reversed : Bool) (l : Label) := l = speaker reversed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 14).take 2 = ["כרבי", "מאיר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 4).take 4 = ["הלכה", "כרבנן", "מיבעי", "ליה"] ∧
     (words.drop 10).take 6 = ["למאי", "דאפכיתו", "ותניתו", "הלכה", "כרבי", "מאיר"]) ∧
    (returnAsIs false .rabbis ∧ returnAsIs true .meir) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (l : Label) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 10).take 6 = ["למאי", "דאפכיתו", "ותניתו", "הלכה", "כרבי", "מאיר"]) ∧
    (¬ (returnAsIs false l ∧ returnAsIs true l)) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.ReversingTheLabelsOfTheRuling
