import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 30b:3. Abaye and Rava on Nehunya ben HaKana's exemption.
MODEL: contrast karet and a different heavenly penalty only. Payment
liability arises no later than the second event. Test exemption alone.
-/
namespace Talmud.PaymentTiming
open Catalog

def exempt (source interpreter : Person) (karet : Prop) (debt event : Nat) :=
  source = «rabbi-nehunya-b-hakanah» ∧ debt = event ∧
  (interpreter = «abaye» ∨ interpreter = «rava» ∧ karet)

theorem split (k : Prop) (d e : Nat) :
    ¬(exempt «rabbi-nehunya-b-hakanah» «abaye» k d e ↔
      exempt «rabbi-nehunya-b-hakanah» «rava» k d e) ↔
      d=e ∧ ¬k := by
  simp [exempt,«abaye»,«rava»]

theorem advance (d e : Nat) (h : d < e) :
    ∀ k v, ¬exempt «rabbi-nehunya-b-hakanah» v k d e := by
  exact fun _ _ r => (Nat.ne_of_lt h) r.2.1

theorem omission :
    ¬∃ test : Prop → Prop, ∀ k d e, d ≤ e →
       (test k ↔ exempt «rabbi-nehunya-b-hakanah» «abaye» k d e) := by
  rintro ⟨f,h⟩
  have a := h False 0 0 (by decide)
  have b := h False 0 1 (by decide)
  simp [exempt] at a b
  exact b a

end Talmud.PaymentTiming
