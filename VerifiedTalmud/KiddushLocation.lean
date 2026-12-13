import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 101a:4. Anan bar Tahlifa reports Samuel repeating kiddush after descending from a roof. Compare the students' house-level proposal in 101a:3.
MODEL: A location has a house and a level. Require the same location in this two-coordinate model. No claim about smaller changes of place.
-/
namespace Talmud.KiddushLocation
open Catalog

structure Site where
  house : Nat
  level : Nat

def sameHouse (x y : Site) := x.house = y.house

def fulfills (v : Person) (x y : Site) :=
  v = «shmuel-(amora)» ∧ sameHouse x y ∧ x.level = y.level

def descent (reporter : Person) (x y : Site) :=
  reporter = «rav-anan-b-tachlifa» ∧ sameHouse x y ∧ y.level < x.level

theorem refutation (x y : Site) (h : descent «rav-anan-b-tachlifa» x y) :
    sameHouse x y ∧ ¬ fulfills «shmuel-(amora)» x y := by
  unfold descent at h
  simp [fulfills]
  grind

theorem distinction (x y : Site) :
    sameHouse x y ∧ ¬ fulfills «shmuel-(amora)» x y ↔
    descent «rav-anan-b-tachlifa» x y ∨ descent «rav-anan-b-tachlifa» y x := by
  simp [fulfills,descent,sameHouse]
  grind

theorem guest (x y : Site) (h : x.house ≠ y.house) :
    fulfills «shmuel-(amora)» x x ∧ ¬ fulfills «shmuel-(amora)» x y := by
  simp [fulfills,sameHouse,h]

end Talmud.KiddushLocation
