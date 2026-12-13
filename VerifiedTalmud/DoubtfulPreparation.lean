import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Beitzah 3:2:1–5.
MODEL: A single holiday and one uncertain item. Distinguish the
interpretation of Gamliel's words, the recipient's choice and the
doctrinal disagreement on an item of doubtful readiness.
-/

namespace Talmud.DoubtfulPreparation
open Catalog

inductive Evidence | yes | uncertain | no
  deriving DecidableEq

abbrev allowed (teacher : Person) (status : Evidence) : Prop :=
  status = .yes ∨ (teacher = «rabbi-yochanan-b-napacha» ∧ status = .uncertain)

theorem onlyUncertain (s : Evidence) :
    (allowed «rabbi-yochanan-b-napacha» s ∧ ¬ allowed «rabbi-yonatan» s) ↔
    s = .uncertain := by
  cases s <;> decide

theorem twoStrict (s : Evidence) :
    (allowed «rabbi-yonatan» s ↔ allowed «rabbi-chanina-b-chama» s) ∧
    (allowed «rabbi-yonatan» s → allowed «rabbi-yochanan-b-napacha» s) := by
  cases s <;> decide

def words (reader recipient : Person) (now : Bool) : Prop :=
  recipient = «rabban-gamliel» ∧
  ((reader = «rav-zera» ∧ now = false) ∨
  (reader = «rebbi-uziel-b-rebbi-onias-of-barat-hauran» ∧ now = true))

theorem differentDates (a b : Bool) (h : words «rav-zera» «rabban-gamliel» a)
    (k : words «rebbi-uziel-b-rebbi-onias-of-barat-hauran» «rabban-gamliel» b) :
    a ≠ b ∧ (b = true ↔ allowed «rabbi-yochanan-b-napacha» .uncertain) := by
  cases a <;> cases b <;> revert h k <;> unfold words <;> decide

theorem choiceInsufficient (accepts : Bool) (h : accepts = false) :
    ∃ a b, words «rav-zera» «rabban-gamliel» a ∧
    words «rebbi-uziel-b-rebbi-onias-of-barat-hauran» «rabban-gamliel» b ∧
    (accepts = true → a = true) ∧ (accepts = true → b = true) ∧ a ≠ b := by
  subst accepts
  exact ⟨false,true,by unfold words; decide⟩

end Talmud.DoubtfulPreparation
