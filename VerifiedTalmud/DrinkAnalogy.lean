import VerifiedTalmud.Catalog

namespace Talmud.DrinkAnalogy
open Catalog

/- SOURCE: Jerusalem Terumot 11:2:1,6.
MODELING: Preserve the transmission through Paregoros and Eliezer son
of Ishmael. Treat the proposed exclusion as an analogy between
spoiled food and drink. Isolate the challenge based on whether
spoilage was present from the outset. -/

def proposal (via source : Person) (badFood badDrink : Prop) :=
  via = «rebbi-paregoros-from-caesarea» ∧ source = «rebbi-eliezer-b-rebbi-ismael» ∧
  (badFood → badDrink)

-- Here badFood and badDrink mean that spoilage excludes the item.
theorem species {A : Type} (food human : Prop) (usable : A → Prop) :
    ¬ proposal «rebbi-paregoros-from-caesarea» «rebbi-eliezer-b-rebbi-ismael»
      food (¬ human ∧ ¬ ∃ species, usable species) ↔
      food ∧ (human ∨ ∃ species, usable species) := by
  unfold proposal
  grind

def applies (via source : Person) (food drink : Bool → Prop) :=
  ∀ initial, proposal via source (food initial) (drink initial)

theorem counterexample (food drink : Bool → Prop) :
    ¬ applies «rebbi-paregoros-from-caesarea» «rebbi-eliezer-b-rebbi-ismael» food drink ↔
      ∃ initial, food initial ∧ ¬ drink initial := by
  simp [applies,proposal]
  grind

theorem initialOnly (food drink : Bool → Prop) (a : food true) (b : ¬ drink true)
    (c : food false → drink false) (whenSpoiled : Bool) :
    proposal «rebbi-paregoros-from-caesarea» «rebbi-eliezer-b-rebbi-ismael»
      (food whenSpoiled) (drink whenSpoiled) ↔ whenSpoiled = false := by
  cases whenSpoiled <;> simp [proposal,a,b]
  exact c

theorem smallestRepair (food drink keep : Bool → Prop) :
    (∀ i, keep i → proposal «rebbi-paregoros-from-caesarea»
      «rebbi-eliezer-b-rebbi-ismael» (food i) (drink i)) ↔
      ∀ i, (food i ∧ ¬ drink i) → ¬ keep i := by
  simp [proposal]
  grind

end Talmud.DrinkAnalogy
