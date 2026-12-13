import VerifiedTalmud.Catalog

namespace Talmud.WitnessAgency
open Catalog

/- SOURCE: Kiddushin 43a:14–15.
MODELING: Sheila denotes the school’s namesake, not an attribution to its founder. Assume otherwise eligible witnesses, one possible agent and a two-witness threshold in the illustration. -/

def verdict (authority : Person) (agents others : Nat) :=
  (authority = «rav» ∧ 2 ≤ others+agents) ∨
  (authority = «rabbi-sheila» ∧ 2 ≤ others)

theorem divide (n : Nat) :
    verdict «rav» 1 n ∧ ¬ verdict «rabbi-sheila» 1 n ↔ n = 1 := by
  have e : «rav» ≠ «rabbi-sheila» := by decide
  simp [verdict,e,Ne.symm e]
  omega

theorem ordinary (n : Nat) :
    verdict «rav» 0 n ↔ verdict «rabbi-sheila» 0 n := by
  have e : «rav» ≠ «rabbi-sheila» := by decide
  simp [verdict,e,Ne.symm e]

theorem noHeadcount :
    ¬ ∃ test : Nat → Prop, ∀ a b, a ≤ 1 →
      (verdict «rabbi-sheila» a b ↔ test (a+b)) := by
  rintro ⟨test,t⟩
  have yes : test 2 := (t 0 2 (by decide)).mp (Or.inr ⟨rfl,by decide⟩)
  have no := (t 1 1 (by decide)).mpr yes
  rcases no with h | h
  · exact absurd h.1 (by decide)
  · omega

end Talmud.WitnessAgency
