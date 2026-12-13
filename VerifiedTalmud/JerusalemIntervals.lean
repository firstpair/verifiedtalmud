import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Berakhot 9:2:11. Simeon Qamateria asks Hiyya bar Abba about repeated
visits to Jerusalem. Preserve the question of the exact thirtieth day.
MODEL: each gap is measured from the previous sighting, not a fixed epoch.
-/

namespace Talmud.JerusalemIntervals
open Catalog

def due (teacher traveler : Person) (boundary : Prop) (gap : Nat) :=
  teacher = «rabbi-chiyya-b-abba» ∧ traveler = «simeon-qamateria» ∧
  (30 < gap ∨ (gap = 30 ∧ boundary))

theorem soleAmbiguity (gap : Nat) :
    (due «rabbi-chiyya-b-abba» «simeon-qamateria» True gap ∧
    ¬due «rabbi-chiyya-b-abba» «simeon-qamateria» False gap) ↔ gap = 30 := by
  simp [due]
  omega

theorem regardless (gap : Nat) :
    (∀ b, due «rabbi-chiyya-b-abba» «simeon-qamateria» b gap) ↔ 30 < gap := by
  constructor
  · intro h
    exact (h False).2.2.resolve_right (fun a => a.2)
  · exact fun h _ => ⟨rfl, rfl, Or.inl h⟩

theorem interruptedVisit (days : Nat) :
    ((∀ b, due «rabbi-chiyya-b-abba» «simeon-qamateria» b days) ∧
      ∃ a c : Nat, a + c = days ∧
        ¬due «rabbi-chiyya-b-abba» «simeon-qamateria» True a ∧
        ¬due «rabbi-chiyya-b-abba» «simeon-qamateria» True c) ↔
      31 ≤ days ∧ days ≤ 58 := by
  rw [regardless]
  simp only [due, true_and, and_true]
  constructor
  · rintro ⟨_, a, c, h, ha, hc⟩
    omega
  · intro h
    exact ⟨by omega, 29, days-29, by omega, by omega, by omega⟩

theorem frequentBound (visits : List Nat)
    (h : ∀ d ∈ visits, ¬due «rabbi-chiyya-b-abba» «simeon-qamateria» True d) :
    visits.sum ≤ 29 * visits.length := by
  induction visits with
  | nil => simp
  | cons a t ih =>
    have ha := h a (by simp)
    have ht := ih (fun d hd => h d (by simp [hd]))
    simp [due] at ha
    simp only [List.sum_cons, List.length_cons]
    omega

end Talmud.JerusalemIntervals
