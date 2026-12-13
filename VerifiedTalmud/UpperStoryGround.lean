import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 117b:12-13. Natan assigns a third to the upper owner when neither can rebuild. Others give a quarter.
MODEL: Compare the two positive shares with exact units and assign the remaining land to the lower owner. No rounding.
-/
namespace Talmud.UpperStoryGround
open Catalog

def share (v : Option Person) (land upper : Nat) :=
  land=if v=some «rabbi-natan-habavli» then 3*upper else 4*upper

theorem difference (n a b : Nat) (h : share (some «rabbi-natan-habavli») n a) (k : share none n b) :
    12*(a-b)=n ∧ n-b-(n-a)=a-b := by
  simp [share] at *; omega

theorem integral (n : Nat) :
    (∃ a b, share (some «rabbi-natan-habavli») n a ∧ share none n b) ↔ n%12=0 := by
  constructor
  · rintro ⟨a,b,h,k⟩; simp [share] at *; omega
  · intro h; exact ⟨n/3,n/4,by simp [share]; omega⟩

end Talmud.UpperStoryGround
