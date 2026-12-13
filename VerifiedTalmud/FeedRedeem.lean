import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Maaser Sheni 2:2:1,7. Gurion reports Yose ben Hanina's reading of Tarfon
on redemption for dogs. Yonah offers a distinction for animal feed.
MODELING: compare the two tests only on redemption for dogs. A collection
is treated item by item, without any inference about mixed batches.
The comparison predicate is meaningful only at these two named positions.
-/

namespace Talmud.FeedRedeem
open Catalog

def feed (view : Person) (edible : Prop) :=
  ¬(view = «rabbi-tarfon» ∨ (view = «rabbi-yonah» ∧ edible))

def reading (reporter : Person) (test : Prop → Prop) :=
  reporter = «rebbi-gorion» ∧ ∀ edible, test edible ↔ feed «rabbi-tarfon» edible

theorem separates (p : Prop → Prop) (g : reading «rebbi-gorion» p)
    (humanFood : Prop) :
    (feed «rabbi-yonah» humanFood ∧ ¬p humanFood) ↔ ¬humanFood := by
  rw [g.2]
  simp [feed, «rabbi-yonah», «rabbi-tarfon»]

theorem divergentStock {α : Type} (edible : α → Prop) :
    (∃ x, ¬(feed «rabbi-tarfon» (edible x) ↔ feed «rabbi-yonah» (edible x))) ↔
       ¬∀ x, edible x := by
  simp [feed, «rabbi-yonah», «rabbi-tarfon»]

theorem completeBatch {α : Type} [Nonempty α] (food : α → Prop) :
    ((∀ x, feed «rabbi-yonah» (food x)) ∧
       ¬∀ x, feed «rabbi-tarfon» (food x)) ↔ ¬∃ x, food x := by
  simp [feed, «rabbi-yonah», «rabbi-tarfon»]

theorem noStatusOnlyTest :
    ¬∃ test : Prop → Prop, ∀ food, test True ↔ feed «rabbi-yonah» food := by
  rintro ⟨f,h⟩
  have yes := h False
  have no := h True
  simp [feed, «rabbi-yonah», «rabbi-tarfon»] at yes no
  exact no yes

end Talmud.FeedRedeem
