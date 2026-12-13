import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Megillah 4:11:3. Simon reports Joshua ben Levi starting with Moses' address to Aaron. Hanania bar Shelemia reports Rav starting with Aaron's answer. The endpoint is shared.
MODEL: Use ordered speech positions and an inclusive endpoint. Distinguish the earlier address and later reply. Limit the comparison to these two definitions of the second account.
-/
namespace Talmud.CalfBoundaries
open Catalog

def restricted (report first : Person) (m a e x : Nat) :=
  ((report = «rabbi-simon» ∧ first = «moses» ∧ m ≤ x) ∨
    (report = «rav-chananiyah-b-shelemya» ∧ first = «aaron» ∧ a ≤ x)) ∧ x ≤ e

theorem narrower (m a e x : Nat) (h : m ≤ a)
    (k : restricted «rav-chananiyah-b-shelemya» «aaron» m a e x) :
    restricted «rabbi-simon» «moses» m a e x := by
  simp [restricted, «moses», «aaron»] at *
  omega

theorem difference (m a e x : Nat) (h : a ≤ e) :
    (restricted «rabbi-simon» «moses» m a e x ∧
    ¬ restricted «rav-chananiyah-b-shelemya» «aaron» m a e x) ↔ m ≤ x ∧ x < a := by
  simp [restricted, «moses», «aaron»]
  omega

theorem extraLength (m a e : Nat) (h : m ≤ a) (k : a ≤ e) :
    (e+1-m) - (e+1-a) = a-m := by
  omega

end Talmud.CalfBoundaries
