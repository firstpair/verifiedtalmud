import VerifiedTalmud.Catalog

namespace Talmud.NovelTeachings
open Catalog
set_option autoImplicit false

def contribution (p : Person) (q r : Person) (known : Person → Prop) := known p ∧ ¬known q ∧ ¬known r

theorem separate (k : Person → Prop) (x : contribution «amemar» «mar-zutra» «rav-ashi» k) : ¬ contribution «mar-zutra» «rav-ashi» «amemar» k ∧ ¬ contribution «rav-ashi» «amemar» «mar-zutra» k := by
  unfold contribution at *
  grind

theorem different (i j k : Person → Prop) (x : contribution «amemar» «mar-zutra» «rav-ashi» i) (y : contribution «mar-zutra» «rav-ashi» «amemar» j) (z : contribution «rav-ashi» «amemar» «mar-zutra» k) : i≠j ∧ j≠k ∧ i≠k := by
  unfold contribution at *
  grind

end Talmud.NovelTeachings
