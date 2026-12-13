import VerifiedTalmud.Catalog

namespace Talmud.AppleMedium
open Catalog
set_option autoImplicit false

def souring (p : Person) (j y c : Prop) := p=«rabbi-yose-b-chanina» ∧ (y ∧ (c ↔ ¬j))

theorem cause (j y c : Prop) (h : souring «rabbi-yose-b-chanina» j y c) : (j ↔ ¬(y ↔ c)) ∧ (c → y) := by
  unfold souring at *
  grind

theorem switch (j y c : Prop) (h : souring «rabbi-yose-b-chanina» j y c) : souring «rabbi-yose-b-chanina» (¬j) y (¬c) ∧ ¬souring «rabbi-yose-b-chanina» (¬j) (¬y) c := by
  unfold souring at *
  grind

end Talmud.AppleMedium
