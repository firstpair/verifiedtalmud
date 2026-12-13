import VerifiedTalmud.Catalog

/-!
SOURCE: Nazir 25a:2-3. Rabbi Yoḥanan’s rule is limited to unallocated funds. Rava rejects including the allocated funds even under the competing derivation.
MODEL: Count units from the two categories in this disposition, not every type of vow.
-/
namespace Talmud.FundScope
open Catalog

def test (v : Person) (free allocated used : Nat) := (v=«rabbi-yochanan-b-napacha» ∨ v=«rava») ∧ used+allocated=free+allocated

theorem loss (f a u : Nat) (h : test «rabbi-yochanan-b-napacha» f a u) :
    f+a-u=a ∧ test «rava» f a u := by
  simp [test,«rabbi-yochanan-b-napacha»,«rava»] at * <;> omega

theorem pool (f a u g b w : Nat) (h : test «rabbi-yochanan-b-napacha» f a u) (k : test «rava» g b w) :
    test «rabbi-yochanan-b-napacha» (f+g) (a+b) (u+w) ∧ u+w≤f+a+g+b := by
  simp [test,«rabbi-yochanan-b-napacha»,«rava»] at * <;> omega

end Talmud.FundScope
