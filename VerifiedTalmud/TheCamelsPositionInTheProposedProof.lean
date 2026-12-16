import VerifiedTalmud.Catalog
/-! 20b:17. Represent the body by equal units. Most requires a strict majority. The proposed proof treats both vessel and animal as held. The cited camel case still requires the head and a majority inside. No generalization to other animals is assumed. -/
namespace Talmud.TheCamelsPositionInTheProposedProof
open Catalog

def words : List String := ["תא", "שמע", "גמל", "שראשו", "ורובו", "מבפנים", "אובסין", "אותו", "מבפנים", "והא", "איבוס", "כמאן", "דנקיט", "מנא", "ונקיט", "לה", "דמיא", "וקא", "בעינן", "ראשה", "ורובה"]

abbrev inside121 (head : Bool) (part total : Nat) := head = true ∧ 2 * part > total

theorem textualCase (n : Nat) :
    ((words.drop 2).take 7 = ["גמל", "שראשו", "ורובו", "מבפנים", "אובסין", "אותו", "מבפנים"]) ∧
    (¬ inside121 true n (2*n)) := by
  refine ⟨by decide, ?_⟩
  unfold inside121
  omega

theorem consequence (p n : Nat) :
    ((words.drop 9).take 8 = ["והא", "איבוס", "כמאן", "דנקיט", "מנא", "ונקיט", "לה", "דמיא"] ∧
     (words.drop 17).take 4 = ["וקא", "בעינן", "ראשה", "ורובה"]) ∧
    (inside121 true p (2*n+1) ↔ n+1 ≤ p) := by
  refine ⟨by decide, ?_⟩
  simp [inside121]; omega

end Talmud.TheCamelsPositionInTheProposedProof
