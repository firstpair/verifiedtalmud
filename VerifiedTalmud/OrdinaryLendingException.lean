import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 116a:8. Rava’s precedent about ordinary loans is distinguished by owners’ reluctance to lend an easily damaged item.
MODEL: Track applicability of the lending inference. Model the exception as defeating a presumption based on ordinarily lent or hired property.
-/
namespace Talmud.OrdinaryLendingException
open Catalog

def test (v : Person) (l h e : Prop) := v=«rava» ∧ ((l ∨ h) ∧ ¬e)

theorem criterion (l h e : Prop) :
    test «rava» l h False ∧ ¬test «rava» l h e ↔ (l ∨ h) ∧ e := by
  simp [test] at * <;> grind

theorem boundary (h e : Prop) :
    (test «rava» True h e ↔ test «rava» False h e) ↔ h ∨ e := by
  simp [test] at * <;> grind

end Talmud.OrdinaryLendingException
