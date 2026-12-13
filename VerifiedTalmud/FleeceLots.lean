import VerifiedTalmud.Catalog

namespace Talmud.FleeceLots
open Catalog

/- SOURCE: Chullin 136b:2–7.
MODELING: Separate Rava’s reported inference from the anonymous suggestion of advice. The price comparison is illustrative. Let each required lot contain an integral number of equal units and assume no transaction cost. -/

def legalReading (p : Person) (distinct separate : Prop) :=
  p = rava ∧ (distinct → separate)

def economic (soft rough units : Nat) := units*rough < units*soft

theorem savings (a b n : Nat) (positive : 0 < n) :
    economic a b n ↔ b < a := by
  exact Nat.mul_lt_mul_left positive

theorem insufficient (a b n : Nat) (positive : 0 < n) (gap : b < a) :
    ∃ separate : Prop, economic a b n ∧ separate ∧
      legalReading rava False separate ∧ legalReading rava True separate := by
  exact ⟨True,(savings _ _ _ positive).mpr gap,trivial,
    ⟨rfl,fun _ => trivial⟩,⟨rfl,fun _ => trivial⟩⟩

theorem noIdentification :
    ¬ ∃ f : Prop → Prop, ∀ distinct separate : Prop,
      legalReading rava distinct separate → (f separate ↔ distinct) := by
  rintro ⟨f,h⟩
  have a := h True True ⟨rfl,id⟩
  have b := h False True ⟨rfl,fun _ => trivial⟩
  exact b.mp (a.mpr trivial)

end Talmud.FleeceLots
