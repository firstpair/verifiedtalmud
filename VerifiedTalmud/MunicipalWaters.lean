import VerifiedTalmud.Catalog
/-! 4:7:2. SOURCE Hisda on conflicting reports concerning a share in a sea or river. MODELING each report is evaluated in its own territory. -/
namespace Talmud.MunicipalWaters
open Catalog

def explained (p : Person) (within sold : Prop) := p = «rav-chisda» ∧ (sold ↔ within)

theorem reconcile (x y : Prop) : explained «rav-chisda» x True ∧ explained «rav-chisda» y False ↔ x ∧ ¬ y := by
  simp [explained]

theorem cannotShare (x y a b : Prop) (h : explained «rav-chisda» x a) (k : explained «rav-chisda» y b) :
    (x ↔ y) ↔ (a ↔ b) := by
  rw [h.2,k.2]

theorem pair (x : Prop) : ¬ (explained «rav-chisda» x True ∧ explained «rav-chisda» x False) := by
  rw [reconcile]
  exact fun e => e.2 e.1

end Talmud.MunicipalWaters
