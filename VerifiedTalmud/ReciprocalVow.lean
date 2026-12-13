import VerifiedTalmud.Catalog

namespace Talmud.ReciprocalVow
open Catalog

/- SOURCE: Jerusalem Talmud Nedarim 1:1:9.
MODELING: Represent the two directions between the parties by two predicates on acts. Formalize Yose ben Hanina’s reciprocal interpretation by combining the directed restrictions. This abstracts from other vow formulas. -/

def blocked (p : Person) (a b : Prop) :=
  a ∨ (p = «rabbi-yose-b-chanina» ∧ b)

theorem difference (a b : Prop) :
    (blocked «rabbi-yose-b-chanina» a b ∧ ¬a) ↔ ¬a ∧ b := by
  unfold blocked
  grind

theorem independent (a b : Prop) :
    blocked «rabbi-yose-b-chanina» a b ↔ blocked «rabbi-yose-b-chanina» b a := by
  unfold blocked
  grind

theorem minimal (a b : Prop) :
    blocked «rabbi-yose-b-chanina» a b ↔
    ∀ f : Prop → Prop → Prop, (∀ x y, x → f x y) →
      (∀ x y, f x y → f y x) → f a b := by
  constructor
  · intro h f extendsA sym
    rcases h with h | ⟨_,h⟩
    · exact extendsA _ _ h
    · exact sym _ _ (extendsA _ _ h)
  · exact fun h => h (blocked «rabbi-yose-b-chanina») (fun _ _ k => .inl k)
      (fun _ _ => (independent _ _).mp)

end Talmud.ReciprocalVow
