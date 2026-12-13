import VerifiedTalmud.Catalog

namespace Talmud.SabbathAccess
open Catalog
set_option autoImplicit false

def extension (p : Person) (f h b : Prop) := p=«rabbi-meir» ∧ (f ∧ (f ∧ b → h))

theorem bridge (f h b : Prop) (x : extension «rabbi-meir» f h b) (n : ¬h) : ¬b ∧ ¬extension «rabbi-meir» f h True := by
  unfold extension at *
  grind

theorem openResult (b : Prop) : (extension «rabbi-meir» True False b ∧ extension «rabbi-meir» True True b) ↔ ¬b := by
  unfold extension at *
  grind

end Talmud.SabbathAccess
