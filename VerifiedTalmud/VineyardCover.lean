import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Kilayim 5:3:4. Halafta ben Shaul requires three handbreadths of earth. Yose restricts this to a round structure. Hiyya reports Yohanan's four of open space with a parallel qualification.
MODEL: Test the two requirements together for round structures only. A fixed vertical budget is an explicit additional assumption.
-/
namespace Talmud.VineyardCover
open Catalog

def enough (spaceReport coverReport : Person) (a b : Nat) :=
  spaceReport = «rabbi-yochanan-b-napacha» ∧ coverReport = «rebbi-halaphta-b-shal» ∧
  4 ≤ a ∧ 3 ≤ b

theorem feasible (n : Nat) :
    (∃ a b, a+b = n ∧ enough «rabbi-yochanan-b-napacha» «rebbi-halaphta-b-shal» a b) ↔ 7 ≤ n := by
  simp only [enough, eq_self, true_and]
  constructor
  · rintro ⟨a,b,h⟩
    omega
  · exact fun h => ⟨4,n-4,by omega⟩

theorem equilibrium (a b : Nat) (h : enough «rabbi-yochanan-b-napacha» «rebbi-halaphta-b-shal» a b)
    (n : a+b ≤ 7) : a = 4 ∧ b = 3 := by
  unfold enough at h
  omega

end Talmud.VineyardCover
