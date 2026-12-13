import VerifiedTalmud.Catalog

namespace Talmud.FullDedication
open Catalog
set_option autoImplicit false

def reverseView (p : Person) (f b c : Prop) := p=«rabbi-elazar-b-shimon» ∧ (b ∧ (c ↔ ¬f))

theorem split (f b c : Prop) (h : reverseView «rabbi-elazar-b-shimon» f b c) : (b ∧ ¬c) ↔ f := by
  unfold reverseView at *
  grind

theorem contrast (b c : Prop) (x : reverseView «rabbi-elazar-b-shimon» True b c) : ¬reverseView «rabbi-elazar-b-shimon» False b c ∧ reverseView «rabbi-elazar-b-shimon» False b (¬c) := by
  unfold reverseView at *
  grind

end Talmud.FullDedication
