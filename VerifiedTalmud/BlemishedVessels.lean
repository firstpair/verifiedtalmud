import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 106a:4. Yaakov bar Idi, Idi bar Sheisha and Mar bar Rav Ashi are particular about different vessels.
MODEL: Lower bounds on evidence of strictness. Test an optional monotone reading along cup, pitcher, barrel.
-/
namespace Talmud.BlemishedVessels
open Catalog

def observed (v : Person) :=
  if v = «mar-b-rav-ashi» then 3 else if v = «rabbi-yaakov-b-idi» then 2 else 1

def fits (v : Person) (ceiling : Nat) := observed v ≤ ceiling ∧ ceiling ≤ 3

theorem inclusion (k : Nat) :
    (fits «mar-b-rav-ashi» k → fits «rabbi-yaakov-b-idi» k) ∧
    (fits «rabbi-yaakov-b-idi» k → fits «rav-idi-b-sheisha» k) := by
  simp [fits, observed, «mar-b-rav-ashi», «rabbi-yaakov-b-idi», «rav-idi-b-sheisha»]
  omega

theorem shared (k : Nat) :
    (fits «rav-idi-b-sheisha» k ∧ fits «rabbi-yaakov-b-idi» k ∧ fits «mar-b-rav-ashi» k)
    ↔ k = 3 := by
  simp [fits, observed, «mar-b-rav-ashi», «rabbi-yaakov-b-idi», «rav-idi-b-sheisha»]
  omega

end Talmud.BlemishedVessels
