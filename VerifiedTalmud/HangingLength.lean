import VerifiedTalmud.Catalog

/-!
SOURCE: Sukkah 16a:9. Yose takes a descending ten-handbreadth wall to suffice. The anonymous teaching excludes a gap of three.
MODEL: Fix the total height and consider walls at least ten long. A shorter-than-three gap meets the opposing floor condition.
-/
namespace Talmud.HangingLength
open Catalog

def admitted (v : Option Person) (length height : Nat) :=
  10≤length ∧ (v=some «rabbi-yose-b-chalafta» ∨ height-length<3)

theorem caseRange (l h : Nat) :
    admitted (some «rabbi-yose-b-chalafta») l h ∧ ¬admitted none l h ↔ 10≤l ∧ l+3≤h := by
  simp [admitted]; omega

theorem possible (h : Nat) :
    (∃ l, admitted (some «rabbi-yose-b-chalafta») l h ∧ ¬admitted none l h) ↔ 13≤h := by
  simp only [caseRange]; constructor
  · rintro ⟨_,_,_⟩; omega
  · exact fun k => ⟨10,by omega,k⟩

end Talmud.HangingLength
