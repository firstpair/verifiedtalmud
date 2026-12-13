import VerifiedTalmud.Catalog

namespace Talmud.LaborWords
open Catalog
set_option autoImplicit false

def formula (p : Person) (v a w : Prop) := p=«rabbi-yose-b-chanina» ∧ ((a ↔ ¬v) ∧ (w ↔ v))

theorem payment (v a w : Prop) (x : formula «rabbi-yose-b-chanina» v a w) : (a ↔ ¬w) ∧ ¬(a ↔ w) := by
  unfold formula at *
  grind

theorem switch (v a w : Prop) (x : formula «rabbi-yose-b-chanina» v a w) : formula «rabbi-yose-b-chanina» (¬v) (¬a) (¬w) ∧ ¬formula «rabbi-yose-b-chanina» (¬v) a w := by
  unfold formula at *
  grind

end Talmud.LaborWords
