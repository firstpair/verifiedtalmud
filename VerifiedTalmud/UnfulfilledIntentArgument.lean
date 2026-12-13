import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Nazir 4:3:3. Rabbi Jacob infers a need for atonement when intended wrongdoing succeeds from the case where it fails.
MODEL: No patronymic supplied. Model a common threshold for both intentional cases and assume the realized case ranks at least as high.
-/
namespace Talmud.UnfulfilledIntentArgument
open Catalog

def test (f r t : Nat) := f≤r ∧ t≤f

theorem criterion (f r t : Nat) (h : test f r t) :
    t≤r ∧ r-t=(f-t)+(r-f) := by
  simp [test] at * <;> grind

theorem boundary (f r t : Nat) (h : f≤r) :
    t≤r ∧ ¬test f r t ↔ f<t ∧ t≤r := by
  simp [test] at * <;> grind

end Talmud.UnfulfilledIntentArgument
