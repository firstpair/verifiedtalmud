import VerifiedTalmud.Catalog
/-! 18a:6. Use the three cases in the argument as a finite sample, recording the relevant features. Neither having sacred days on both sides nor having an additional offering alone implies a ban on work in this sample. The final distinction by sacred assembly separates the three examples exactly as the conclusion does. This finite comparison does not establish a general rule about work on every day. -/
namespace Talmud.TheIntermediateDaysAndTwoObjections
open Catalog

def words : List String := ["ששת", "ימי", "בראשית", "יוכיחו", "שיש", "קדושה", "לפניהן", "ולאחריהן", "ומותרין", "בעשיית", "מלאכה", "מה", "לששת", "ימי", "בראשית", "שאין", "בהן", "קרבן", "מוסף", "תאמר", "בחולו", "של", "מועד", "שיש", "בו", "קרבן", "מוסף", "ראש", "חדש", "יוכיח", "שיש", "בו", "קרבן", "מוסף", "ומותר", "בעשיית", "מלאכה", "מה", "לראש", "חדש", "שאין", "קרוי", "מקרא", "קדש", "תאמר", "בחולו", "של", "מועד", "שקרוי", "מקרא", "קדש", "הואיל", "וקרוי", "מקרא", "קדש", "דין", "הוא", "שאסור", "בעשיית", "מלאכה"]

structure Day where
 adjacent : Bool
 additional : Bool
 calledHoly : Bool
 workAllowed : Bool
def ordinary : Day := ⟨true,false,false,true⟩
def newMoon : Day := ⟨false,true,false,true⟩
def intermediate : Day := ⟨true,true,true,false⟩
def sample := [ordinary,newMoon,intermediate]

theorem textualCase  :
    ((words.drop 0).take 4 = ["ששת", "ימי", "בראשית", "יוכיחו"] ∧
     (words.drop 27).take 3 = ["ראש", "חדש", "יוכיח"] ∧
     (words.drop 37).take 7 = ["מה", "לראש", "חדש", "שאין", "קרוי", "מקרא", "קדש"]) ∧
    ((∃ x ∈ sample, x.adjacent = true ∧ x.workAllowed = true) ∧ (∃ y ∈ sample, y.additional = true ∧ y.workAllowed = true)) := by
  refine ⟨by decide, ?_⟩
  exact ⟨⟨ordinary,by simp [sample],rfl,rfl⟩,⟨newMoon,by simp [sample],rfl,rfl⟩⟩

theorem consequence  :
    ((words.drop 44).take 7 = ["תאמר", "בחולו", "של", "מועד", "שקרוי", "מקרא", "קדש"] ∧
     (words.drop 51).take 9 = ["הואיל", "וקרוי", "מקרא", "קדש", "דין", "הוא", "שאסור", "בעשיית", "מלאכה"]) ∧
    (∀ x ∈ sample, x.calledHoly = true ↔ x.workAllowed = false) := by
  refine ⟨by decide, ?_⟩
  intro x hx; simp [sample] at hx; rcases hx with rfl|rfl|rfl <;> decide

end Talmud.TheIntermediateDaysAndTwoObjections
