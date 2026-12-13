import VerifiedTalmud.Catalog

namespace Talmud.CourtyardTerms
open Catalog

/- SOURCE: Jerusalem Talmud Megillah 3:3:1.
MODELING: Compare conditions at sale separately from later use. Treat Meir’s recall clause as a necessary test, the Sages’ exclusions as sale purposes, and Judah’s courtyard route as allowing any subsequent use. Do not extend the model to public synagogues or ruins. -/

inductive Purpose where | court | bath | tannery | immersion | water | other
open Purpose
def excluded (x : Purpose) := x = bath ∨ x = tannery ∨ x = immersion ∨ x = water
def route (p : Person) (x : Purpose) (reversible : Prop) :=
  (p = «rabbi-meir» ∧ reversible) ∨ (p = «rabbi-yehudah-b-ilai» ∧ x = court)

theorem gap (x : Purpose) (r : Prop) :
    (route «rabbi-yehudah-b-ilai» x r ∧ ¬route «rabbi-meir» x r)
    ↔ x = court ∧ ¬r := by
  have h : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  simp [route,h,Ne.symm h]

theorem overlap (x : Purpose) (r : Prop) (h : route «rabbi-yehudah-b-ilai» x r) :
    ¬excluded x := by
  have k : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  simp [route,Ne.symm k] at h
  simp [h,excluded]

theorem twoTimes (y : Purpose) (bad : excluded y) :
    ∃ x, route «rabbi-yehudah-b-ilai» x False ∧ ¬excluded x ∧ x ≠ y := by
  refine ⟨court,by simp [route],by simp [excluded],?_⟩
  rintro rfl
  simp [excluded] at bad

end Talmud.CourtyardTerms
