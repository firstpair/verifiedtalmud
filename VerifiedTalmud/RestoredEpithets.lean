import VerifiedTalmud.Catalog
/-! 69b:14–15. EXPOSITION Model the two specific omissions in the account transmitted by Rabbi Yehoshua ben Levi. -/
namespace Talmud.RestoredEpithets
open Catalog

inductive Epithet where | great | mighty | awesome deriving DecidableEq
abbrev retained (p : Person) (e : Epithet) :=
  p = «moses» ∨ (p = «jeremiah» ∧ e ≠ .awesome) ∨ (p = «daniel» ∧ e ≠ .mighty)

theorem common (e : Epithet) :
    (retained «jeremiah» e ∧ retained «daniel» e) ↔ e = .great := by
  cases e <;> decide

theorem recover (e : Epithet) :
    retained «moses» e ↔ retained «jeremiah» e ∨ retained «daniel» e := by
  cases e <;> decide

theorem identify (p : Person) (h : p = «jeremiah» ∨ p = «daniel») :
    (¬retained p .awesome ↔ p = «jeremiah») ∧ (¬retained p .mighty ↔ p = «daniel») := by
  rcases h with rfl|rfl <;> decide

end Talmud.RestoredEpithets
