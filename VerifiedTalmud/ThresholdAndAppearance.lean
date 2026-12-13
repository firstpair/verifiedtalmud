import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 94b:1-3. Yose’s complete removal is explained by the appearance of intentional maintenance.
MODEL: Contrast complete removal with reduction strictly below the threshold. For each se’a use eighths of a qab so a quarter is two units. Model one positive batch size n, initially at or above the threshold.
-/
namespace Talmud.ThresholdAndAppearance
open Catalog

def remove (v : Option Person) (n x : Nat) :=
  if v=some «rabbi-yose-b-chalafta» then x else x-(2*n-1)

theorem margin (n x : Nat) (h : 0<n) (k : 2*n≤x) :
    remove (some «rabbi-yose-b-chalafta») n x-remove none n x=2*n-1 := by
  simp [remove]; omega

theorem boundary (n : Nat) (h : 0<n) :
    remove none n (2*n)=1 ∧ remove (some «rabbi-yose-b-chalafta») n (2*n)>1 := by
  simp [remove]; omega

end Talmud.ThresholdAndAppearance
