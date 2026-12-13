import VerifiedTalmud.Catalog
/-! 44a:9. APPLICATION Divide the lien between the basic amount secured from betrothal and the addition secured from marriage. -/
namespace Talmud.ContractLienDates
open Catalog

def secured (p : Person) (base addition : Nat) (married : Bool) :=
  if p = «rabbi-elazar-b-shimon» ∧ married = false then base else base + addition

theorem change (b a : Nat) :
    secured «rabbi-elazar-b-shimon» b a true - secured «rabbi-elazar-b-shimon» b a false = a := by simp [secured]

theorem equalDates (b a : Nat) :
    secured «rabbi-elazar-b-shimon» b a true = secured «rabbi-elazar-b-shimon» b a false ↔ a = 0 := by simp [secured]

end Talmud.ContractLienDates
