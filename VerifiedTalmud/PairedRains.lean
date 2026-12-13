import VerifiedTalmud.Catalog

namespace Talmud.PairedRains
open Catalog
set_option autoImplicit false

def saying (p : Person) (r f g : Prop) := (p=«rabbi-tanchum-b-chanilai» ∧ (r → f)) ∨ (p=«rabbi-tanhum-son-of-rav-hiyya-of-kefar-akko» ∧ (¬r → g))

theorem alternatives (r f g : Prop) (x : saying «rabbi-tanchum-b-chanilai» r f g) (y : saying «rabbi-tanhum-son-of-rav-hiyya-of-kefar-akko» r f g) : f ∨ g := by
  have distinct : «rabbi-tanchum-b-chanilai» ≠ «rabbi-tanhum-son-of-rav-hiyya-of-kefar-akko» := by decide
  unfold saying at *
  grind

theorem indeterminacy (f g : Prop) : ((saying «rabbi-tanchum-b-chanilai» True f g ∧ saying «rabbi-tanhum-son-of-rav-hiyya-of-kefar-akko» True f g) ∧ (saying «rabbi-tanchum-b-chanilai» False f g ∧ saying «rabbi-tanhum-son-of-rav-hiyya-of-kefar-akko» False f g)) ↔ f ∧ g := by
  have distinct : «rabbi-tanchum-b-chanilai» ≠ «rabbi-tanhum-son-of-rav-hiyya-of-kefar-akko» := by decide
  unfold saying at *
  grind

end Talmud.PairedRains
