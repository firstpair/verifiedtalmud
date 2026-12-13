import VerifiedTalmud.Catalog
/-! SOURCE Meilah 7a:7–8. MODELING Pappa’s limitation on Akiva’s statement, restricted to cases with exactly one of the two materials taken out. The additional conditions discussed later are held fixed. -/
namespace Talmud.OutsideDistinction
open Catalog

def permits (reporter authority : Person) (meat blood : Prop) :=
  reporter = «rav-pappa» ∧ authority = «rabbi-akiva» ∧ meat ∧ ¬blood
def single (a b : Prop) := (a ∨ b) ∧ ¬(a ∧ b)
theorem resolve (m b : Prop) (h : single m b) : permits «rav-pappa» «rabbi-akiva» m b ↔ ¬b := by
  unfold single at h
  simp only [permits,true_and]
  grind
theorem reverse (m b : Prop) :
    single m b ↔ permits «rav-pappa» «rabbi-akiva» m b ∨ permits «rav-pappa» «rabbi-akiva» b m := by
  simp only [single,permits,true_and]
  grind
theorem insufficient : (True ∨ False) ∧ (False ∨ True) ∧
    permits «rav-pappa» «rabbi-akiva» True False ∧ ¬ permits «rav-pappa» «rabbi-akiva» False True := by simp [permits]

end Talmud.OutsideDistinction
