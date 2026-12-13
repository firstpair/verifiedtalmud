import VerifiedTalmud.Catalog
/-! 2b:10–11. Pappa separates the choice of person valued from the function of the payment. -/
namespace Talmud.RansomValuation
open Catalog

def amount (p : Person) (victim owner : Nat) := if p = «rabbi-yishmael-b-yohanan-b-berokah» then owner else victim
def reconstruction (p : Person) (v o : Nat) :=
  if p = «rav-pappa» then [(true,v),(true,amount «rabbi-yishmael-b-yohanan-b-berokah» v o)] else []
theorem distinct (v o : Nat) : (reconstruction «rav-pappa» v o).Nodup ↔ v ≠ o := by simp [reconstruction,amount]
theorem common (v o : Nat) :
    (reconstruction «rav-pappa» v o).map Prod.fst = [true,true] ∧
    (reconstruction «rav-pappa» v o).map Prod.snd = [v,amount «rabbi-yishmael-b-yohanan-b-berokah» v o] := by simp [reconstruction]
theorem underdetermined (n : Nat) : ∃ o, o ≠ n ∧ amount «rabbi-yishmael-b-yohanan-b-berokah» o n = amount «rabbi-yishmael-b-yohanan-b-berokah» n n := by
  exact ⟨n+1,by omega,by simp [amount]⟩

end Talmud.RansomValuation
