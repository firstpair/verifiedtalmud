import VerifiedTalmud.Catalog

namespace Talmud.LocustRent
open Catalog

/- SOURCE: Jerusalem Talmud Bava Metzia 9:5:1–2.
MODELING: For scorched crops, combine the directional-area test and sowing condition as explicit hypotheses. Apply Judah’s monetary exception on top of that baseline for comparison, without attributing the whole combination to one speaker. -/

def area (p : Person) (burned : Nat → Prop) := p = «rav-huna» ∧ ∀ i, burned i
def sownTest (via source : Person) (sown : Prop) :=
  via = «rabbi-shimon-b-abba» ∧ source = «rabbi-yochanan-b-napacha» ∧ sown
def reduced (p : Person) (baseline cash : Prop) :=
  p = «rabbi-yehudah-b-ilai» ∧ baseline ∧ ¬ cash

theorem difference (a c : Prop) :
    (a ∧ ¬ reduced «rabbi-yehudah-b-ilai» a c) ↔ a ∧ c := by
  simp [reduced]
  <;> grind

theorem failure (b : Nat → Prop) (s : Prop) :
    ¬ (area «rav-huna» b ∧ sownTest «rabbi-shimon-b-abba» «rabbi-yochanan-b-napacha» s) ↔
    (∃ i, ¬ b i) ∨ ¬ s := by
  simp [area,sownTest]
  <;> grind

theorem insufficient (b : Nat → Prop) (a : area «rav-huna» b) :
    (∀ i, b i) ∧ ¬ sownTest «rabbi-shimon-b-abba» «rabbi-yochanan-b-napacha» False := by
  exact ⟨a.2,fun h => h.2.2⟩

end Talmud.LocustRent
