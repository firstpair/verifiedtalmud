import VerifiedTalmud.Catalog

namespace Talmud.HarvestTitle
open Catalog

/- SOURCE: Chagigah 18a:2–4.
MODELING: Test two readings of an agricultural festival name. A literal reading requires an available work occasion during the festival or a supplementary period. A seasonal reading requires only the appropriate season. Do not derive a number of supplementary days from the title. -/

def reading (p : Person) (season ordinary extra : Prop) :=
  (p = «rabbi-shimon-b-lakish» ∧ (ordinary ∨ extra)) ∨
  (p = «rabbi-yochanan-b-napacha» ∧ season)

theorem inference (s o : Prop) :
    (∀ e, reading «rabbi-shimon-b-lakish» s o e → e) ↔ ¬o := by
  have h : «rabbi-shimon-b-lakish» ≠ «rabbi-yochanan-b-napacha» := by decide
  constructor
  · exact fun k a => k False (.inl ⟨rfl,.inl a⟩)
  · unfold reading
    grind

theorem counterexample (s : Prop) :
    (reading «rabbi-yochanan-b-napacha» s False False ∧
      ¬reading «rabbi-shimon-b-lakish» s False False) ↔ s := by
  have h : «rabbi-shimon-b-lakish» ≠ «rabbi-yochanan-b-napacha» := by decide
  simp [reading,h]

theorem underdetermined (a b : Nat) (x : 0 < a) (y : 0 < b) :
    reading «rabbi-shimon-b-lakish» True False (0 < a) ↔
    reading «rabbi-shimon-b-lakish» True False (0 < b) := by
  simp [reading,x,y]

end Talmud.HarvestTitle
