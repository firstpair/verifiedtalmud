import VerifiedTalmud.Catalog
/-! 9b:2. Only the two strict inequalities given here are assigned outcomes. -/
namespace Talmud.TreeShadeStrict
open Catalog

def words : List String := ["גמ׳", "אמר", "רבא", "לא", "שנו", "אלא", "באילן", "שצלתו", "מרובה", "מחמתו", "אבל", "חמתו", "מרובה", "מצלתו", "כשרה"]

def fit (p : Person) (shade sun : Nat) : Option Bool :=
  if p ≠ «rava» then none else if sun < shade then some false else if shade < sun then some true else none
theorem threshold (s l : Nat) : fit «rava» s l = some true ↔ 2*s < s+l := by
  by_cases h : s < l <;> by_cases g : l < s <;> simp [fit,h,g] <;> omega
theorem tie (s l : Nat) : fit «rava» s l = none ↔ s = l := by
  by_cases h : s < l <;> by_cases g : l < s <;> simp [fit,h,g] <;> omega
theorem swap (s l : Nat) : fit «rava» s l = (fit «rava» l s).map (!·) := by
  simp [fit]; split <;> split <;> simp_all <;> omega

end Talmud.TreeShadeStrict
