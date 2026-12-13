import VerifiedTalmud.Catalog

namespace Talmud.BentWall
open Catalog

/- SOURCE: Jerusalem Sukkah 1:11:1–2. Rabbi Hiyya distinguishes
an air gap of three handbreadths from disqualified roofing at
the wall of four cubits. The discussion invokes the bent wall.

MODELING: uniform positive measurement units. One handbreadth
is h ticks and one cubit is c ticks. Neither a particular ratio
nor the rule for a central strip is assumed. A passing result
concerns only this edge test, with other conditions fixed. -/
inductive Edge where | air | roofing
  deriving DecidableEq
open Edge

def limit (h c : Nat) : Edge → Nat
  | air => 3*h
  | roofing => 4*c

def passes (p : Person) (h c width : Nat) (e : Edge) :=
  p = «rabbi-chiyya» ∧ width < limit h c e

theorem difference (h c width : Nat) :
    (passes «rabbi-chiyya» h c width roofing ∧ ¬ passes «rabbi-chiyya» h c width air)
      ↔ 3*h ≤ width ∧ width < 4*c := by
  simp [passes,limit]
  omega

theorem boundary (h c : Nat) (pos : 0 < h) (scale : h ≤ c) :
    passes «rabbi-chiyya» h c (3*h-1) air ∧
    ¬ passes «rabbi-chiyya» h c (3*h) air ∧
    passes «rabbi-chiyya» h c (3*h) roofing ∧
    ¬ passes «rabbi-chiyya» h c (4*c) roofing := by
  simp [passes,limit]
  omega

theorem same_units (h c n : Nat) (e : Edge) (k : Nat) (pos : 0 < k) :
    passes «rabbi-chiyya» (k*h) (k*c) (k*n) e ↔ passes «rabbi-chiyya» h c n e := by
  have eq : limit (k*h) (k*c) e = k * limit h c e := by
    cases e <;> simp [limit, Nat.mul_left_comm]
  simp [passes,eq,Nat.mul_lt_mul_left pos]

theorem maximum_growth (h c w added : Nat) (e : Edge)
    (ok : passes «rabbi-chiyya» h c w e) :
    passes «rabbi-chiyya» h c (w+added) e ↔ added ≤ limit h c e - w - 1 := by
  simp [passes] at *
  omega

/- SOURCE: Rabbi Yitzhak b. Elyashiv compares pourable mud
which contributes to a pool's measure without being a point
of immersion. Likewise the roof can complete an enclosure
without permitting sleep below that strip.

MODELING: locate a point x by distance from the wall. The
strip occupies [0,w) in a span [0,total). The expression
"clear" tests only whether this objection applies. It grants
no affirmative permission in the rest of the booth. -/
def clear (p : Person) (w total x : Nat) :=
  p = «rabbi-yitzhak-b-elyashiv» ∧ w ≤ x ∧ x < total

theorem usable_length (w total block : Nat) (positive : 0 < block) :
    (∃ x, clear «rabbi-yitzhak-b-elyashiv» w total x ∧ x + block ≤ total) ↔
      w + block ≤ total := by
  constructor
  · rintro ⟨x,h,a⟩
    have := h.2.1
    omega
  · intro h
    exact ⟨w, ⟨rfl,Nat.le_refl _,by omega⟩,h⟩

theorem structural_not_local (h c w total : Nat) (span : w ≤ total) :
    (passes «rabbi-chiyya» h c w roofing ∧
      ∃ x, x < total ∧ ¬ clear «rabbi-yitzhak-b-elyashiv» w total x) ↔
      0 < w ∧ w < 4*c := by
  simp [passes,limit,clear]
  constructor
  · rintro ⟨a,x,b,d⟩
    grind
  · intro h
    exact ⟨h.2,0,by omega,by grind⟩

theorem combined_test (h c w total block : Nat) (positive : 0 < block) :
    (passes «rabbi-chiyya» h c w roofing ∧ ¬ passes «rabbi-chiyya» h c w air ∧
      ∃ x, clear «rabbi-yitzhak-b-elyashiv» w total x ∧ x + block ≤ total) ↔
    3*h ≤ w ∧ w < 4*c ∧ w + block ≤ total := by
  rw [← and_assoc, difference, usable_length w total block positive]
  exact and_assoc

end Talmud.BentWall
