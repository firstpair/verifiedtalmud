import VerifiedTalmud.Catalog

namespace Talmud.ReadingRepair
open Catalog

/- SOURCE: Jerusalem Megillah 4:5:2. Rabbi Yohanan's reader
who replaces an interrupted reader starts at the beginning.
The opening and closing blessings must frame the whole reading.

MODELING: use a half-open interval of verses. The interrupted
reading lacks a closing blessing. Test which restart permits
one complete reading from the designated opening to the end.
Compare this with mere coverage by the union of the readings. -/
def heard (first stop restart finish : Nat) :=
  ∀ i, first ≤ i → i < finish → i < stop ∨ restart ≤ i

def framed (via teacher : Person) (first restart finish : Nat) :=
  via = «rabbi-abba-b-r-hiyya-b-abba» ∧ teacher = «rabbi-yochanan-b-napacha» ∧
  first ≤ restart ∧ ∀ i, first ≤ i → i < finish → restart ≤ i

theorem continuous (a b c d : Nat) (ab : a ≤ b) (bd : b < d) :
    heard a b c d ↔ c ≤ b := by
  constructor
  · intro h
    have := h b ab bd
    omega
  · intro h i _ _
    omega

theorem restart_forced (a c d : Nat) (h : a < d) :
    framed «rabbi-abba-b-r-hiyya-b-abba» «rabbi-yochanan-b-napacha» a c d ↔ c = a := by
  constructor
  · intro f
    exact Nat.le_antisymm (f.2.2.2 a (Nat.le_refl _) h) f.2.2.1
  · rintro rfl
    exact ⟨rfl,rfl,Nat.le_refl _,fun _ lo _ => lo⟩

theorem gapless_but_incomplete (a b c d : Nat) (ab : a ≤ b) (bd : b < d) (ac : a ≤ c) :
    (heard a b c d ∧ ¬ framed «rabbi-abba-b-r-hiyya-b-abba» «rabbi-yochanan-b-napacha» a c d)
      ↔ a < c ∧ c ≤ b := by
  rw [continuous _ _ _ _ ab bd,restart_forced _ _ _ (by omega)]
  omega

theorem repair_cost (a b c d : Nat) (ab : a ≤ b) (bd : b < d)
    (h : framed «rabbi-abba-b-r-hiyya-b-abba» «rabbi-yochanan-b-napacha» a c d) :
    (b-a) + (d-c) = (d-a) + (b-a) := by
  rw [(restart_forced _ _ _ (by omega)).mp h]
  omega

/- SOURCE: :3. The next reader of a five-verse paragraph
interrupted after three takes the remaining two plus three
from the following paragraph. This is a distinct case from
replacement after incapacity. -/
theorem minimum_not_enough (n : Nat) :
    (3 ≤ 2+n ∧ ¬ 3 ≤ n) ↔ n = 1 ∨ n = 2 := by
  omega

/- The chain including Rabbi Simeon Shara and Rabbi Hinena
bar Andreas requires correction for a mistaken word. Zeira
gives אם versus ואם as a concrete instance. Compare words in
an otherwise identical text. -/
def correction (via₁ via₂ : Person) (said written : List String) :=
  via₁ = «rebbi-simeon-shara» ∧ via₂ = «rebbi-hinena-b-andreas» ∧ said ≠ written

theorem substitution (left right : List String) (a b : String) :
    correction «rebbi-simeon-shara» «rebbi-hinena-b-andreas»
      (left ++ a :: right) (left ++ b :: right) ↔ a ≠ b := by
  simp [correction]

theorem conjunction (left right : List String) :
    (left ++ "אם" :: right).length = (left ++ "ואם" :: right).length ∧
    correction «rebbi-simeon-shara» «rebbi-hinena-b-andreas»
      (left ++ "אם" :: right) (left ++ "ואם" :: right) := by
  rw [substitution]
  simp

/- Rabbi Simeon of Terbenth distinguishes division followed
by integrated repetition from division alone. Words seen in
fragments need not have been read together. -/
def reunited (p : Person) (text : List String) (readings : List (List String)) :=
  p = «rebbi-simeon-the-teacher-of-terbenth» ∧ text ∈ readings

theorem parts_vs_whole (a b : List String) (ha : a ≠ []) (hb : b ≠ []) :
    ¬ reunited «rebbi-simeon-the-teacher-of-terbenth» (a++b) [a,b] ∧
    reunited «rebbi-simeon-the-teacher-of-terbenth» (a++b) [a,b,a++b] := by
  simp [reunited,ha,hb]

end Talmud.ReadingRepair
