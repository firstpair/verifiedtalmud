import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Metzia 1:4:2. Resh Lakish invokes the four cubits with an express declaration in his answers. Yohanan insists on the hand.
MODEL: Compare actual possession with the extra proposed route. Leave the distance boundary as a predicate.
-/
namespace Talmud.DeclaredReach
open Catalog

def acquired (v : Person) (held near said : Prop) :=
  held ∨ (v=«rabbi-shimon-b-lakish» ∧ near ∧ said)

theorem disagreement (h n s : Prop) :
    (acquired «rabbi-shimon-b-lakish» h n s ∧ ¬acquired «rabbi-yochanan-b-napacha» h n s) ↔
      ¬h ∧ n ∧ s := by
  simp [acquired,«rabbi-shimon-b-lakish»,«rabbi-yochanan-b-napacha»] <;> grind

theorem examples (h n s : Nat → Prop) :
    (∀ i, acquired «rabbi-shimon-b-lakish» (h i) (n i) (s i) ↔
      acquired «rabbi-yochanan-b-napacha» (h i) (n i) (s i)) ↔
    ¬∃ i, n i ∧ s i ∧ ¬h i := by
  simp [acquired,«rabbi-shimon-b-lakish»,«rabbi-yochanan-b-napacha»] <;> grind

end Talmud.DeclaredReach
