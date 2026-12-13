import VerifiedTalmud.Catalog
/-! 9:2:2. DISPUTE Separate error of judgment, Torah, Mishnah and statements of elders. The passage extends the Mishnah controversy to the elders. -/
namespace Talmud.MistakeReview
open Catalog

inductive ErrorKind where | judgment | torah | mishnah | elders deriving DecidableEq
abbrev reverseDecision (p : Person) (k : ErrorKind) :=
  k = .torah ∨ (p = «rabbi-shimon-b-lakish» ∧ (k = .mishnah ∨ k = .elders))

theorem exactScope (k : ErrorKind) :
    (reverseDecision «rabbi-shimon-b-lakish» k ∧ ¬ reverseDecision «rabbi-yochanan-b-napacha» k) ↔
      k = .mishnah ∨ k = .elders := by
  cases k <;> decide

theorem extension (p : Person) (h : p = «rabbi-yochanan-b-napacha» ∨ p = «rabbi-shimon-b-lakish») :
    (reverseDecision p .mishnah ↔ reverseDecision p .elders) ∧
    (reverseDecision p .elders ↔ p = «rabbi-shimon-b-lakish») := by
  rcases h with rfl|rfl <;> decide

theorem distinguish (x y : ErrorKind) :
    ((reverseDecision «rabbi-shimon-b-lakish» x ↔ reverseDecision «rabbi-shimon-b-lakish» y) ∧
      (reverseDecision «rabbi-yochanan-b-napacha» x ↔ reverseDecision «rabbi-yochanan-b-napacha» y)) ↔
    x = y ∨ (x = .mishnah ∧ y = .elders) ∨ (x = .elders ∧ y = .mishnah) := by
  cases x <;> cases y <;> decide

end Talmud.MistakeReview
