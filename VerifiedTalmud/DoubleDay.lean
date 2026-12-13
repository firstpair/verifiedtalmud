import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Eruvin 3:7:2. Eliezer allows different directions over two days but not over halves of a day. The sages challenge the distinction.
MODEL: Two half-day slots per day. Codes denote directions or town.
-/
namespace Talmud.DoubleDay
open Catalog

def coherent (v : Person) (a b c d : Nat) :=
  a=b ∧ c=d ∧ (v=«rabbi-eliezer-b-hyrcanus» ∨ b=c)

theorem separates (a b c d : Nat) :
    (coherent «rabbi-eliezer-b-hyrcanus» a b c d ∧ ¬ (a=b ∧ b=c ∧ c=d)) ↔
    a=b ∧ c=d ∧ a≠d := by
  simp [coherent]; grind

theorem fixedEnds (a b c d : Nat) (h : coherent «rabbi-eliezer-b-hyrcanus» a b c d) :
    (a=d ↔ b=c) := by
  simp [coherent] at h; grind

end Talmud.DoubleDay
