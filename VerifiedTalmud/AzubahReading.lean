import VerifiedTalmud.Catalog
/-! Sotah 12a:2–4. The homily identifies Azubah with Miriam and
reads a marriage as figurative begetting. Interpret textual labels locally,
without merging people in the index. -/
namespace Talmud.AzubahReading
open Catalog

def resolve (name : Person) := if name = «azubah» then «miriam» else name
def marriage (x y : Person) := x = «caleb-b-hesron» ∧ y = «miriam»
def asBegotten (x label : Person) (forHeaven : Prop) := marriage x (resolve label) ∧ forHeaven
theorem labels (p : Person) : resolve p = «miriam» ↔ p = «azubah» ∨ p = «miriam» := by
  unfold resolve
  grind
theorem condition (m : Prop) : asBegotten «caleb-b-hesron» «azubah» m ↔ m := by
  simp [asBegotten,marriage,resolve]
theorem substitution (p : Person) (m : Prop) :
    asBegotten p «azubah» m ↔ asBegotten p «miriam» m := by
  simp [asBegotten,resolve]
theorem inversion (p q : Person) (m : Prop) (h : asBegotten p q m) :
    p = «caleb-b-hesron» ∧ (q = «azubah» ∨ q = «miriam») ∧ m := by
  exact ⟨h.1.1,(labels q).mp h.1.2,h.2⟩

end Talmud.AzubahReading
