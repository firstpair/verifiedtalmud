import VerifiedTalmud.Catalog

namespace Talmud.HeadsAllocation
open Catalog
set_option autoImplicit false

def authority (p : Person) (f h : Prop) := p=«rabbi-eliezer-b-hyrcanus» ∧ (f → h)

theorem joint (a b x y : Prop) (h : authority «rabbi-eliezer-b-hyrcanus» a x) (k : authority «rabbi-eliezer-b-hyrcanus» b y) (u : a ∧ b) : x ∧ y := by
  unfold authority at *
  grind

theorem direction (f h : Prop) (a : authority «rabbi-eliezer-b-hyrcanus» f h) (x : ¬h) : ¬f ∧ authority «rabbi-eliezer-b-hyrcanus» False True := by
  unfold authority at *
  grind

end Talmud.HeadsAllocation
