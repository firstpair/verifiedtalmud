import VerifiedTalmud.Catalog

namespace Talmud.GuardianBurden
open Catalog

/- SOURCE: Jerusalem Talmud Bava Kamma 4:4:5.
MODELING: Two possible sources of the entire payment. The parallel oath dispute is an analogy, not an identification of the two legal questions. -/

def burden (teacher : Person) (total estate guardian : Nat) :=
  (teacher = «rabbi-yochanan-b-napacha» ∧ estate = total ∧ guardian = 0) ∨
  (teacher = «rabbi-yose-b-chanina» ∧ estate = 0 ∧ guardian = total)

theorem preserved {p t e g} (h : burden p t e g) : e+g = t ∧ (e = 0 ∨ g = 0) := by
  unfold burden at h
  omega

theorem common (t : Nat) :
    (∃ e g, burden «rabbi-yochanan-b-napacha» t e g ∧
      burden «rabbi-yose-b-chanina» t e g) ↔ t = 0 := by
  have ne : «rabbi-yochanan-b-napacha» ≠ «rabbi-yose-b-chanina» := by decide
  simp [burden,ne,Ne.symm ne]
  omega

theorem identify {p t e g} (h : burden p t e g) (pos : 0 < t) :
    (p = «rabbi-yose-b-chanina» ↔ 0 < g) ∧
    (p = «rabbi-yochanan-b-napacha» ↔ 0 < e) := by
  have ne : «rabbi-yochanan-b-napacha» ≠ «rabbi-yose-b-chanina» := by decide
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> simp [ne,Ne.symm ne,pos]

end Talmud.GuardianBurden
