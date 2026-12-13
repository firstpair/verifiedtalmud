import VerifiedTalmud.Catalog

namespace Talmud.LeviticalArea
open Catalog

/- SOURCE: Jerusalem Sotah 5:3:1–2. Rabbi Eliezer son of
Rabbi Yose the Galilean's exposition in :2 takes 1,000 out of
2,000, yielding a quarter in open land. Rabbi Yose b. Abun
compares the squares on 50 and 100.

MODELING: test two different geometries, similar squares and
square belts measured from a finite city wall. Neither is an
assertion about the shape of a historical city. -/
def area (x : Nat) := x * x

def allocation (p : Person) (inner outer : Nat) :=
  p = «rabbi-eliezer-b-r-yose-hagelili» ∧ inner = 1000 ∧ outer = 2000

theorem double_square (n : Nat) : area (n+n) = 4 * area n := by
  simp [area, Nat.add_mul, Nat.mul_add]
  omega

theorem open_and_fields (i o : Nat)
    (h : allocation «rabbi-eliezer-b-r-yose-hagelili» i o) :
    area o = 4 * area i ∧ area o - area i = 3 * area i ∧ o = 2 * i := by
  have : o = i + i := by obtain ⟨_,rfl,rfl⟩ := h; decide
  rw [this, double_square]
  omega

def belt (city depth : Nat) := area (city + 2 * depth) - area city

theorem wall_correction (city i o : Nat)
    (h : allocation «rabbi-eliezer-b-r-yose-hagelili» i o) :
    4 * belt city i = belt city o + 8000 * city := by
  obtain ⟨_,rfl,rfl⟩ := h
  simp [belt, area, Nat.add_mul, Nat.mul_add, Nat.mul_comm city]
  omega

theorem exact_quarter (city i o : Nat)
    (h : allocation «rabbi-eliezer-b-r-yose-hagelili» i o) :
    4 * belt city i = belt city o ↔ city = 0 := by
  have := wall_correction city i o h
  omega

/- SOURCE: :2 gives two 20-by-20 installments for the 40-by-40
hall. Hold depth and grain density constant in comparing loads. -/
def proposal (p : Person) (whole part : Nat) :=
  p = «rav-huna» ∧ whole = 40 ∧ part = 20

def measure (p : Person) (unit larger : Nat) :=
  p = «rebbi-yose-b-rebbu-abun» ∧ unit = 50 ∧ larger = 100

theorem common_ratio (x y u v : Nat)
    (a : proposal «rav-huna» x y) (b : measure «rebbi-yose-b-rebbu-abun» u v) :
    area x = 4 * area y ∧ area v = 4 * area u := by
  obtain ⟨_,rfl,rfl⟩ := a
  obtain ⟨_,rfl,rfl⟩ := b
  exact ⟨double_square 20,double_square 50⟩

theorem installments (whole part load k : Nat)
    (h : proposal «rav-huna» whole part) (positive : 0 < load) :
    (k * (area part * load) = area whole * load ↔ k = 4) ∧
    2 * (2 * (area part * load)) = area whole * load := by
  obtain ⟨_,rfl,rfl⟩ := h
  have pos : 0 < area 20 * load := Nat.mul_pos (by decide) positive
  rw [show area 40 = 4 * area 20 from double_square 20,Nat.mul_assoc 4,
    ← Nat.mul_assoc 2]
  exact ⟨⟨fun e => Nat.eq_of_mul_eq_mul_right pos e,fun e => by rw [e]⟩,rfl⟩

/- SOURCE: :3. In Hebrew the difficulty is raised for the
Sabbath-limit interpretation, whereas the English reverses
the assignments. Treat inheritance of a measuring method as
a proposed premise and leave the question unresolved. -/
def reading (p : Person) (derived : Prop) :=
  (p = Person.akiva ∧ derived) ∨
  (p = «rabbi-eliezer-b-r-yose-hagelili» ∧ ¬ derived)

def tensionFree (authority : Person) (derived levite sabbath : Prop) :=
  authority = «rav-chisda» ∧ ¬ levite ∧ (derived → sabbath → levite)

theorem transfer_test (p : Person) (d : Prop) (h : reading p d) :
    (∃ l, tensionFree «rav-chisda» d l True) ↔ p = «rabbi-eliezer-b-r-yose-hagelili» := by
  have ne : Person.akiva ≠ «rabbi-eliezer-b-r-yose-hagelili» := by decide
  rcases h with ⟨rfl,a⟩ | ⟨rfl,a⟩
  · simp [tensionFree, a, ne]
  · exact ⟨fun _ => rfl,fun _ => ⟨False,rfl,id,fun hd => (a hd).elim⟩⟩

theorem akiva_conditional (d l s : Prop) (h : reading Person.akiva d) :
    tensionFree «rav-chisda» d l s ↔ ¬ l ∧ ¬ s := by
  have ne : Person.akiva ≠ «rabbi-eliezer-b-r-yose-hagelili» := by decide
  simp [reading,ne] at h
  simp [tensionFree,h]
  grind

end Talmud.LeviticalArea
