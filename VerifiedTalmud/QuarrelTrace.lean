import VerifiedTalmud.Catalog

namespace Talmud.QuarrelTrace
open Catalog
set_option autoImplicit false

def suspicion (p : Person) (f a b : Prop) := p=«rav» ∧ (f → a ∨ b)

theorem shared (a b c : Prop) (x : suspicion «rav» True a b) (y : suspicion «rav» True b c) (z : ¬b) : a ∧ c := by
  unfold suspicion at *
  grind

theorem nonunique : (suspicion «rav» True True False ∧ suspicion «rav» True False True) ∧ ¬ suspicion «rav» True False False := by
  unfold suspicion at *
  grind

end Talmud.QuarrelTrace
