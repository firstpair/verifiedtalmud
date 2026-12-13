import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shabbat 14:1:2. Zeira compares the speakers' other statements about skin. Johanan limits equivalence to prohibition and impurity, while Resh Lakish extends it to the penalty.
MODEL: distinguish the explicit comparison from the disputed attribution concerning the eight species.
-/
namespace Talmud.HideClassification
open Catalog

inductive Use where
  | prohibition | impurity | penalty

def flesh (v : Person) (u : Use) :=
  (v = «rabbi-yochanan-b-napacha» ∧ u ≠ .penalty) ∨ v = «rabbi-shimon-b-lakish»

theorem diagnostic (u : Use) :
    ¬(flesh «rabbi-yochanan-b-napacha» u ↔ flesh «rabbi-shimon-b-lakish» u) ↔
    u = .penalty := by
  simp [flesh,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»]

theorem inference (dispute : Person → Prop)
    (split : dispute «rabbi-yochanan-b-napacha» ↔ ¬dispute «rabbi-shimon-b-lakish»)
    (bridge : ∀ p, flesh p .penalty → dispute p) :
    dispute «rabbi-shimon-b-lakish» ∧ ¬dispute «rabbi-yochanan-b-napacha» := by
  have := bridge «rabbi-shimon-b-lakish» (Or.inr rfl)
  grind

theorem notBySplitAlone :
    ∃ dispute : Person → Prop, (dispute «rabbi-yochanan-b-napacha» ↔
      ¬ dispute «rabbi-shimon-b-lakish») ∧ dispute «rabbi-yochanan-b-napacha» ∧
      flesh «rabbi-shimon-b-lakish» .penalty := by
  exact ⟨fun v => v = «rabbi-yochanan-b-napacha»,
    by simp [flesh,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»]⟩

end Talmud.HideClassification
