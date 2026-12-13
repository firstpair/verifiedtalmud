import VerifiedTalmud.Catalog

/-!
SOURCE: Sukkah 7b:19–21, 8a:1–10, 8b:1.
DISPUTE: Rabbi Yohanan's twenty-four seats are compared to Rabbi's
four-by-four square. Mar Keshisha proposes denser seating. The
alternative of excluding the seated ring appears under the name
Rav Asi at 8a:8. No generation is selected for that name.
MODELING: Use fifteenths of a cubit, the passage's approximations
circumference = 3 times diameter and diagonal = 7/5 times side.
This reconstructs an argument, not Euclidean geometry. Vary the
seat count only to test numerical thresholds.
-/

namespace Talmud.RoundSukkah
open Catalog

def square (teacher : Person) (circ : Nat) :=
  teacher = «rabi» ∧ 4*7*3*3 ≤ circ

def seats (teacher : Person) (n : Nat) :=
  teacher = «rabbi-yochanan-b-napacha» ∧ 24 ≤ n

def dense (speaker : Person) (n circ : Nat) :=
  speaker = «mar-keshisha-son-of-rav-hisda» ∧ 3*circ = 2*15*n

def interior (n : Nat) := n*15 - 2*15*3

theorem width_insufficient (c : Nat) :
    (4*3*15 ≤ c ∧ ¬ square «rabi» c) ↔ 180 ≤ c ∧ c < 252 := by
  simp [square]

theorem projections :
    ¬ square «rabi» (16*15) ∧ square «rabi» (16*15 + 12) ∧
    ∀ n, n < 12 → ¬ square «rabi» (16*15+n) := by
  simp [square]
  omega

theorem density_threshold (n c : Nat)
    (h : dense «mar-keshisha-son-of-rav-hisda» n c) :
    square «rabi» c ↔ 26 ≤ n := by
  unfold dense at h
  simp [square]
  omega

theorem lenient_window (n c : Nat)
    (h : dense «mar-keshisha-son-of-rav-hisda» n c) :
    (seats «rabbi-yochanan-b-napacha» n ∧ ¬ square «rabi» c) ↔ n = 24 ∨ n = 25 := by
  rw [density_threshold n c h]
  simp [seats]
  omega

theorem strict_window (n : Nat) :
    (square «rabi» (interior n) ∧ ¬ seats «rabbi-yochanan-b-napacha» n) ↔ n = 23 := by
  simp [interior, square, seats]
  omega

theorem spare_space (n : Nat) (h : seats «rabbi-yochanan-b-napacha» n) :
    square «rabi» (interior n) ∧ interior n = 252 + 18 + 15*(n-24) := by
  unfold seats at h
  simp [square, interior]
  omega

theorem tolerance (slack : Nat) :
    ((∃ n, seats «rabbi-yochanan-b-napacha» n ∧
       square «rabi» (interior n) ∧ interior n ≤ 252+slack) ↔ 18 ≤ slack) ∧
    ((∃ n, seats «rabbi-yochanan-b-napacha» n ∧
       square «rabi» (15*n) ∧ 15*n ≤ 252+slack) ↔ 108 ≤ slack) := by
  simp only [seats, square, interior, eq_self, true_and]
  constructor <;> constructor
  · rintro ⟨n,h⟩
    omega
  · exact fun h => ⟨24,by omega⟩
  · rintro ⟨n,h⟩
    omega
  · exact fun h => ⟨24,by omega⟩

theorem caesarea_excess (side : Nat) :
    15*(4*side + 2*side) = (7*3*3)*side + 27*side ∧
    (15*(4*side + 2*side) = (7*3*3)*side ↔ side = 0) := by
  omega

end Talmud.RoundSukkah
