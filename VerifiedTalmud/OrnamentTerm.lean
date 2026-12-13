import VerifiedTalmud.Catalog

namespace Talmud.OrnamentTerm
open Catalog

/- SOURCE: Jerusalem Talmud Ketubot 7:3:1–2.
MODELING: Restrict to the explicitly limited duration in the discussion of the poor. A positive bound measured in ticks covers the half-open interval from start to end. Test Yohanan’s festival qualification by asking whether a given festival falls within that interval. No maximum is inferred from Ulla’s ten-year example. -/

def covered (start length feast : Nat) :=
  start ≤ feast ∧ feast < start + length
def unrestricted (p : Person) (s n f : Nat) :=
  (p = «ulla-bar-yishmael» ∨ p = «rabbi-yochanan-b-napacha») ∧
    (p = «rabbi-yochanan-b-napacha» → ¬covered s n f)

theorem difference (s n f : Nat) :
    (unrestricted «ulla-bar-yishmael» s n f ∧ ¬unrestricted «rabbi-yochanan-b-napacha» s n f)
    ↔ s ≤ f ∧ f-s < n := by
  have h : «ulla-bar-yishmael» ≠ «rabbi-yochanan-b-napacha» := by decide
  simp [unrestricted,h,covered]
  <;> omega

theorem firstFestival (s n f g : Nat) (a : s ≤ f) (b : f ≤ g) :
    (unrestricted «rabbi-yochanan-b-napacha» s n f ∧
      unrestricted «rabbi-yochanan-b-napacha» s n g) ↔ n ≤ f-s := by
  simp [unrestricted,covered]
  <;> omega

theorem extension (s n f k : Nat) (a : s ≤ f)
    (ok : unrestricted «rabbi-yochanan-b-napacha» s n f) :
    ¬unrestricted «rabbi-yochanan-b-napacha» s (n+k) f ↔ f-(s+n) < k := by
  simp [unrestricted,covered] at *
  <;> omega

end Talmud.OrnamentTerm
