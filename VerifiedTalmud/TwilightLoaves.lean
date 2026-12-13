import VerifiedTalmud.Catalog

namespace Talmud.TwilightLoaves
open Catalog
set_option autoImplicit false

def removal (p : Person) (r n o : Prop) := p=«rava» ∧ (r ∧ (r → ¬n) ∧ (o → n))

theorem prevent (r n o : Prop) (x : removal «rava» r n o) : ¬o ∧ ¬n := by
  unfold removal at *
  grind

theorem otherAnswer (r n o : Prop) (h : ¬r) (k : ¬n) (j : o → n) : ¬o ∧ ¬removal «rava» r n o := by
  unfold removal at *
  grind

end Talmud.TwilightLoaves
