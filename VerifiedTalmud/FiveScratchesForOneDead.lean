import VerifiedTalmud.Catalog
/-! 20a:9. One scratch for five dead, or five scratches for one dead, makes him liable for each one. The count is modeled as scratches times dead. One scratch for one dead incurs one set of lashes. The count is modeled as scratches times dead. -/
namespace Talmud.FiveScratchesForOneDead
open Catalog

def words : List String := ["מתני׳", "הקורח", "קרחה", "בראשו", "והמקיף", "פאת", "ראשו", "והמשחית", "פאת", "זקנו", "והשורט", "שריטה", "אחת", "על", "המת", "חייב", "שרט", "שריטה", "אחת", "על", "חמשה", "מתים", "או", "חמש", "שריטות", "על", "מת", "אחד", "חייב", "על", "כל", "אחת", "ואחת"]

abbrev lashes (scratches dead : Nat) : Nat := scratches * dead

theorem textualCase (n : Nat) :
    ((words.drop 16).take 17 = ["שרט", "שריטה", "אחת", "על", "חמשה", "מתים", "או", "חמש", "שריטות", "על", "מת", "אחד", "חייב", "על", "כל", "אחת", "ואחת"]) ∧
    (lashes 1 5 = 5 ∧ lashes 5 1 = 5 ∧ lashes n 1 = n) := by
  refine ⟨by decide, ?_⟩
  simp [lashes]

theorem consequence (d : Nat) :
    ((words.drop 10).take 6 = ["והשורט", "שריטה", "אחת", "על", "המת", "חייב"]) ∧
    (lashes 1 1 = 1 ∧ lashes 0 d = 0) := by
  refine ⟨by decide, ?_⟩
  simp [lashes]

end Talmud.FiveScratchesForOneDead
