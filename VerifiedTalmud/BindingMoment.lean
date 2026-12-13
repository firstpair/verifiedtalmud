import VerifiedTalmud.Catalog

namespace Talmud.BindingMoment
open Catalog

/- SOURCE: Jerusalem Talmud Peah 4:4:1–2.
MODELING: Take conversion at tick c, harvest at h and binding at b. Treat a conversion at an event tick as already effective. Compare Judah’s binding-time test and the Sages’ link to standing grain under the reported explanation. -/

def subjectTo (p : Person) (c h b : Nat) :=
  (p = «rabbi-yehudah-b-ilai» ∧ c ≤ b) ∨ (p = rav ∧ c ≤ h)

theorem disputed (c h b : Nat) :
    (subjectTo «rabbi-yehudah-b-ilai» c h b ∧ ¬subjectTo rav c h b) ↔
      h < c ∧ c ≤ b := by
  have ne : «rabbi-yehudah-b-ilai» ≠ rav := by decide
  simp [subjectTo,ne,Ne.symm ne]
  <;> omega

theorem converse (c h b : Nat) (ordered : h ≤ b)
    (e : subjectTo rav c h b) : subjectTo «rabbi-yehudah-b-ilai» c h b := by
  have ne : «rabbi-yehudah-b-ilai» ≠ rav := by decide
  simp [subjectTo,ne,Ne.symm ne] at *
  <;> omega

theorem opportunity (h b : Nat) :
    (∃ c, subjectTo «rabbi-yehudah-b-ilai» c h b ∧ ¬subjectTo rav c h b)
      ↔ h < b := by
  simp only [disputed]
  constructor
  · rintro ⟨_,_,_⟩
    omega
  · exact fun k => ⟨b,k,Nat.le_refl _⟩

end Talmud.BindingMoment
