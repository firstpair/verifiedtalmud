import VerifiedTalmud.Catalog
/-! 50b:2–3. QUESTION Rav Ahadvoi bar Ami asks how to treat a gift while the debtor retains assets. Compare protection by purchase loss and by reciprocal benefit. -/
namespace Talmud.ChannelOfGift
open Catalog

abbrev shield (asker : Person) (wide paid benefit : Bool) :=
  asker = «rav-achadvoi-b-ami» ∧ (paid = true ∨ (wide = true ∧ benefit = true))

theorem difference (p b : Bool) :
    (shield «rav-achadvoi-b-ami» true p b ∧ ¬shield «rav-achadvoi-b-ami» false p b) ↔ p = false ∧ b = true := by
  cases p <;> cases b <;> decide

theorem insufficient (x : Bool) :
    (∀ p b, p = true → (shield «rav-achadvoi-b-ami» x p b ↔ shield «rav-achadvoi-b-ami» false p b)) ∧
    (shield «rav-achadvoi-b-ami» x false true ↔ x = true) := by
  cases x <;> simp [shield]

end Talmud.ChannelOfGift
