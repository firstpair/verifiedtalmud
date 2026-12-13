import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Demai 6:5:1-6. Yoḥanan's reading of the mixed press adds the doubtful portion in the partner's hand.
MODEL: Use the half-share gloss in the English witness. Track assessment bases separately, without equating the actual tithe rates.
-/
namespace Talmud.PressShare
open Catalog

def schedule (v : Person) (certain doubtful : Nat) :=
  v=«rabbi-yochanan-b-napacha» ∧ certain=2*doubtful

theorem recover (a b : Nat) (h : schedule «rabbi-yochanan-b-napacha» a b) :
    (a+b)%3=0 ∧ (a+b)/3=b := by
  simp [schedule] at h; omega

theorem merge (a b c d : Nat) (h : schedule «rabbi-yochanan-b-napacha» a b) :
    schedule «rabbi-yochanan-b-napacha» (a+c) (b+d) ↔ schedule «rabbi-yochanan-b-napacha» c d := by
  simp [schedule] at *; omega

end Talmud.PressShare
