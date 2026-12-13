import VerifiedTalmud.Catalog
/-! 4:2:3. Compare how much of the purchase must be delivered to avoid the stated censure. Use a common unit and assume the buyer has paid at most the whole price. -/
namespace Talmud.DepositRemedy
open Catalog

def due (who : Person) (divisible : Bool) (paid total : Nat) :=
  if who = «rav-hiyya-b-yosef» ∧ divisible then paid else total

theorem discrepancy (d : Bool) (p t : Nat) (h : p ≤ t) :
    due «rav-hiyya-b-yosef» d p t ≠ due «rabbi-yochanan-b-napacha» d p t ↔ d = true ∧ p < t := by
  cases d <;> simp [due,show «rabbi-yochanan-b-napacha» ≠ «rav-hiyya-b-yosef» by decide] <;> omega

theorem separatingOffer (p t : Nat) :
    (∃ n, due «rav-hiyya-b-yosef» true p t ≤ n ∧ n < due «rabbi-yochanan-b-napacha» true p t) ↔ p < t := by
  simp [due,show «rabbi-yochanan-b-napacha» ≠ «rav-hiyya-b-yosef» by decide]
  exact ⟨fun ⟨_,a,b⟩ => Nat.lt_of_le_of_lt a b, fun k => ⟨p, Nat.le_refl _, k⟩⟩

theorem wholeItem (p t : Nat) :
    due «rav-hiyya-b-yosef» false p t = t ∧ due «rabbi-yochanan-b-napacha» false p t = t := by simp [due]

end Talmud.DepositRemedy
