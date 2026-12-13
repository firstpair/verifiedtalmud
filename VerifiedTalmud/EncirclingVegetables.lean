import VerifiedTalmud.Catalog

namespace Talmud.EncirclingVegetables
open Catalog

/- SOURCE: Jerusalem Talmud Kilayim 2:6:3.
MODELING: Read the restriction as encircling, not adjacency. Compare Meir's bulbous vegetables, Yehuda's grain exclusion and Shimon's unrestricted permission on disjoint crops. -/

def meir (p : Person) (bulbs : Prop) := p=«rabbi-meir» ∧ bulbs

def yehuda (p : Person) (grain : Prop) := p=«rabbi-yehudah-b-ilai» ∧ ¬grain

def shimon (p : Person) (field : Prop) := p=«shimon-bar-yochai» ∧ field

theorem intermediateReading (bulbs : Prop) (grain : Prop) : ¬(bulbs ∧ grain) → (meir «rabbi-meir» bulbs → yehuda «rabbi-yehudah-b-ilai» grain) ∧ (yehuda «rabbi-yehudah-b-ilai» grain ∧ ¬meir «rabbi-meir» bulbs ↔ ¬grain ∧ ¬bulbs) := by
  unfold meir yehuda at *
  grind

theorem threeOutcomes (bulbs : Prop) (grain : Prop) (field : Prop) : field → ¬(bulbs ∧ grain) → ¬(meir «rabbi-meir» bulbs ↔ yehuda «rabbi-yehudah-b-ilai» grain) → shimon «shimon-bar-yochai» field ∧ yehuda «rabbi-yehudah-b-ilai» grain ∧ ¬grain := by
  unfold meir yehuda shimon at *
  grind

end Talmud.EncirclingVegetables
