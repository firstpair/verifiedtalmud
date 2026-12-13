import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Metzia 8:9:2. Resh Lakish specifies placement and Yohanan specifies the wording “a dwelling like this”.
MODEL: Compare readings of the scope of the replacement case as independent triggers.
-/
namespace Talmud.DwellingTriggers
open Catalog

def covered (v : Person) (placed words : Prop) :=
  (v = «rabbi-shimon-b-lakish» ∧ placed) ∨
  (v = «rabbi-yochanan-b-napacha» ∧ words)

theorem concordance (p w : Prop) :
    (covered «rabbi-shimon-b-lakish» p w ↔ covered «rabbi-yochanan-b-napacha» p w) ↔
    (p ↔ w) := by
  simp [covered, «rabbi-shimon-b-lakish», «rabbi-yochanan-b-napacha»]

theorem possibleCases (p w : Nat → Prop) :
    (∀ i, covered «rabbi-shimon-b-lakish» (p i) (w i) →
      covered «rabbi-yochanan-b-napacha» (p i) (w i)) ↔
    ¬ ∃ i, p i ∧ ¬w i := by
  simp [covered, «rabbi-shimon-b-lakish», «rabbi-yochanan-b-napacha»]

end Talmud.DwellingTriggers
