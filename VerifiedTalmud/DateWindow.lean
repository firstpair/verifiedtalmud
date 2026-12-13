import VerifiedTalmud.Catalog

/-!
SOURCE: Yoma 80b:5. Rava questions a common eating window despite the larger Yom Kippur measure. Abaye ties the limit to relief within that time.
MODEL: Hold a single eating episode and time window fixed. Compare only the quantity and duration tests for an olive and a larger date.
-/
namespace Talmud.DateWindow
open Catalog

def relief (v : Person) (date window amount elapsed : Nat) :=
  v=«abaye» ∧ date≤amount ∧ elapsed≤window

theorem difference (o d w a t : Nat) :
    ((o≤a ∧ t≤w) ∧ ¬relief «abaye» d w a t) ↔ t≤w ∧ o≤a ∧ a<d := by
  simp [relief]; omega

theorem repair (d w a t x : Nat) :
    relief «abaye» d w (a+x) t ↔ t≤w ∧ d-a≤x := by
  simp [relief]; omega

end Talmud.DateWindow
