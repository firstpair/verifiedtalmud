import VerifiedTalmud.Catalog

namespace Talmud.RulingLocations
open Catalog

/- SOURCE: Horayot 7b:2.
MODELING: Compare the scope of Abaye’s proposed example to Rava’s more general explanation. These concern clear cases of two prohibitions. A narrower example does not assert denial of all other cases. -/

def covers (p : Person) (apart two : Prop) :=
  (p = abaye ∧ apart ∧ two) ∨ (p = rava ∧ two)

theorem gap (a t : Prop) :
    (covers rava a t ∧ ¬covers abaye a t) ↔ t ∧ ¬a := by
  have h : abaye ≠ rava := by decide
  simp [covers,h,Ne.symm h]
  <;> grind

theorem projection (t : Prop) :
    (∃ a, covers abaye a t) ↔ (∀ b, covers rava b t) := by
  have h : abaye ≠ rava := by decide
  simp [covers,h,Ne.symm h]
  exact fun _ => ⟨True,trivial⟩

theorem independent (a b t : Prop) :
    covers rava a t ↔ covers rava b t := by
  simp [covers]
  <;> grind

end Talmud.RulingLocations
