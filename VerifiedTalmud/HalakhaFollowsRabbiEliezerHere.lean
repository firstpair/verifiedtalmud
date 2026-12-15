import VerifiedTalmud.Catalog
/-! 7b:1. The statement is that, despite the other view, the halakha follows Rabbi Eliezer; the first flag is the opposing view, the second Rabbi Eliezer’s ruling, and only the second decides. Rabbi Eliezer, the Tanna Rabbi Eliezer ben Hyrcanus whose ruling on the woman’s period is under discussion; anyone the model marks as followed is he. -/
namespace Talmud.HalakhaFollowsRabbiEliezerHere
open Catalog

def words : List String := ["אבל", "הלכה", "כרבי", "אליעזר"]

abbrev practice (_sagesView eliezerView : Bool) : Bool := eliezerView
abbrev followed (p : Person) : Bool := decide (p = «rabbi-eliezer-b-hyrcanus»)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 2).take 2 = ["כרבי", "אליעזר"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 0).take 2 = ["אבל", "הלכה"]) ∧
    (practice s true = true ∧ practice s false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 1).take 3 = ["הלכה", "כרבי", "אליעזר"]) ∧
    (∀ p : Person, followed p = true → p = «rabbi-eliezer-b-hyrcanus») := by
  refine ⟨by decide, ?_⟩
  intro p h
  exact of_decide_eq_true h

end Talmud.HalakhaFollowsRabbiEliezerHere
