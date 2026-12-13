import VerifiedTalmud.Catalog

namespace Talmud.ReturnMaturity
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 13:6:1.
MODELING: Restrict to initial divorce as a minor in the case with a complete divorce. Let ages increase from return to the later decision. Assume Eliezer’s general objection persists. -/

def allowed (p : Option Person) (maturity back now : Nat) :=
  p≠some Person.eliezer ∧ (maturity≤back ∨ (back<maturity ∧ maturity≤now))

theorem splitCase (m a b : Nat) (h : a≤b) : (allowed none m a b ∧ ¬allowed (some Person.eliezer) m a b) ↔ m≤b := by
  simp [allowed] <;> omega

theorem waitTime (m a n : Nat) (h : a<m) : (allowed none m a (a+n) ∧ ¬allowed (some Person.eliezer) m a (a+n)) ↔ m-a≤n := by
  simp [allowed] <;> omega

end Talmud.ReturnMaturity
