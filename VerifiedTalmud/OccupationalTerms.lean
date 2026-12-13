import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Ketubot 7:9:2. Zeira infers that meqammets denotes the dung collector because the tanner is separately enumerated. Compare the original list at 7:9:1.
MODEL: Restrict to the two candidate meanings and explicitly assume the list avoids redundant occupation names.
-/
namespace Talmud.OccupationalTerms
open Catalog

inductive Trade where
  | collector | tanner

def compatible (v : Person) (nonredundant : Prop) (sense : Trade) :=
  v = «rav-zera» ∧ (nonredundant → sense ≠ .tanner)

theorem unique (n : Prop) :
    (∀ t, compatible «rav-zera» n t → t = .collector) ↔ n := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hn
    have bad := h .tanner (by simp [compatible,hn])
    cases bad
  · intro h t k
    cases t
    · rfl
    · exact False.elim (k.2 h rfl)

theorem alternative :
    ∃ n, compatible «rav-zera» n .collector ∧ compatible «rav-zera» n .tanner := by
  exact ⟨False,by simp [compatible]⟩

end Talmud.OccupationalTerms
