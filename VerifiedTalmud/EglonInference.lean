import VerifiedTalmud.Catalog

namespace Talmud.EglonInference
open Catalog
set_option autoImplicit false

/- Rows mark hearer status, columns mark explicitness. Model the normative
    bridge from precedent as a premise, rather than deriving duty from conduct. -/
def precedent (messenger king : Person) (R : Bool → Bool → Prop) :=
  messenger = «ehud» ∧ king = «eglon» ∧ R false false

def hearer (R : Bool → Bool → Prop) := ∀ n, R false n → R true n
def wording (R : Bool → Bool → Prop) := ∀ h, R h false → R h true

theorem stronger (R : Bool → Bool → Prop)
    (h : precedent «ehud» «eglon» R) (x : hearer R) (y : wording R) :
    R true true := x true (y false h.2.2)

theorem missing_hearer :
    ∃ R, precedent «ehud» «eglon» R ∧ wording R ∧ ¬R true true := by
  exact ⟨fun h _ => h = false,⟨rfl,rfl,rfl⟩,fun _ e => e,by decide⟩

theorem missing_wording :
    ∃ R, precedent «ehud» «eglon» R ∧ hearer R ∧ ¬R true true := by
  exact ⟨fun _ n => n = false,⟨rfl,rfl,rfl⟩,fun _ e => e,by decide⟩

end Talmud.EglonInference
