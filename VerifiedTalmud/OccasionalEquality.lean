import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Horayot 2:7:3. The analogy is a challenge to the transfer of an
inference, not a rejection by logic alone of the particular conclusion.
MODEL: two settings for a prohibited act. The second half tracks only
the day-based responses about equality of the offering.
-/

namespace Talmud.OccasionalEquality
open Catalog

def reading (sage : Person) (left defiled : Prop) :=
  sage = «rabbi-yochanan-b-napacha» ∧ (left → ¬defiled)

def challenge (sage : Person) (married defiled : Prop) :=
  (sage = «rebbi-ashian» ∨ sage = «rabbi-yonah») ∧
  ¬(married → ¬defiled)

theorem challengeRequiresBoth (M D : Prop) :
    challenge «rebbi-ashian» M D ↔ M ∧ D := by
  simp [challenge]

theorem transferFails (L S M D : Prop)
    (_h : reading «rabbi-yochanan-b-napacha» L S)
    (objection : challenge «rabbi-yonah» M D) :
    ¬((L → ¬S) → (M → ¬D)) := by
  exact fun transfer => objection.2 (transfer _h.2)

theorem scopedReadingConsistent :
    ∃ L S M D : Prop, L ∧ reading «rabbi-yochanan-b-napacha» L S ∧
      challenge «rebbi-ashian» M D ∧ challenge «rabbi-yonah» M D := by
  exact ⟨True, False, True, True, trivial, ⟨rfl, fun _ => id⟩,
    ⟨Or.inl rfl, fun h => h trivial trivial⟩, ⟨Or.inr rfl, fun h => h trivial trivial⟩⟩

inductive Role where | prince | priests | anointed

def agrees (role : Role) (atonement : Bool) : Prop :=
  match role with
  | .prince => atonement = true
  | .priests => atonement = false
  | .anointed => False

theorem someDay (r : Role) : (∃ d, agrees r d) ↔ r ≠ .anointed := by
  cases r <;> simp [agrees]

theorem noCommonDay : ¬∃ d, ∀ r : Role, r ≠ .anointed → agrees r d := by
  rintro ⟨d, h⟩
  have hp : d = true := h .prince (by simp)
  have hc : d = false := h .priests (by simp)
  simp [hp] at hc

end Talmud.OccasionalEquality
