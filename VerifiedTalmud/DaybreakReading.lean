import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Berakhot 1:2:1,7.
MODEL: Completion times on a common grid, with the starting condition
already satisfied. Take the two endpoints as inclusive. The length of a
seasonal hour and the relation of sunrise to the day's origin are inputs.
-/

namespace Talmud.DaybreakReading
open Catalog

def early (reporter teacher : Person) (ridge t : Nat) : Prop :=
  reporter = «rebbi-zevadiah-b-rebbi-jacob-b-zavdi» ∧ teacher = «rabbi-yonah» ∧ t ≤ ridge

def later (speaker : Person) (origin hour t : Nat) : Prop :=
  speaker = «rabbi-yehoshua-b-hananyah» ∧ t ≤ origin + 3 * hour

theorem gap (r o h : Nat) :
    (∃ t, later «rabbi-yehoshua-b-hananyah» o h t ∧
      ¬ early «rebbi-zevadiah-b-rebbi-jacob-b-zavdi» «rabbi-yonah» r t) ↔
    r < o + 3*h := by
  constructor
  · rintro ⟨t,e,l⟩
    simp [early,later] at e l
    omega
  · intro g
    exact ⟨r+1,⟨rfl,by omega⟩,by simp [early]⟩

theorem remaining (t o h : Nat) (e : later «rabbi-yehoshua-b-hananyah» o h t) :
    ∀ d, later «rabbi-yehoshua-b-hananyah» o h (t+d) ↔ d ≤ o + 3*h - t := by
  intro d
  simp [later] at *
  omega

def reading (teacher : Person) (limited forgot : Bool) (r endTime t : Nat) : Prop :=
  teacher = «rav» ∧ (t ≤ r ∨ (t ≤ endTime ∧ (limited = false ∨ forgot = true)))

theorem distinguishes (f : Bool) (r e t : Nat) :
    (reading «rav» false f r e t ∧ ¬ reading «rav» true f r e t) ↔
    f = false ∧ r < t ∧ t ≤ e := by
  cases f <;> simp [reading] <;> omega

theorem agreementBeyondSunrise (r e t : Nat) (hr : r < t) :
    (∀ b, reading «rav» b true r e t) ↔ t ≤ e := by
  simp [reading]
  omega

theorem indistinguishable (r e : Nat) :
    (∀ f t, reading «rav» false f r e t ↔ reading «rav» true f r e t) ↔ e ≤ r := by
  constructor
  · intro h
    have := (h false e).mp (by simp [reading])
    simpa [reading] using this
  · intro he f t
    simp [reading]
    grind

end Talmud.DaybreakReading
