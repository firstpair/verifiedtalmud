import VerifiedTalmud.Catalog

namespace Talmud.BurdenContext
open Catalog

/- SOURCE: Jerusalem Talmud Nedarim 7:3:1.
MODELING: Judah’s example concerns the person who made the vow after carrying a burdensome load. Distinguish carrying wool or flax on the back from using it as covering. Exclude contexts for which no account of intention is given. -/

def restricted (speaker : Person) (wool flax back : Prop) :=
  speaker=«rabbi-yehudah-b-ilai» ∧ (wool ∨ flax) ∧ back

theorem interchangeable (b : Prop) :
    (restricted «rabbi-yehudah-b-ilai» True False b ∧
    restricted «rabbi-yehudah-b-ilai» False True b) ↔ b := by
  simp [restricted]

theorem useEssential :
    ¬∃ f : Prop → Prop → Prop, ∀ w l b, f w l ↔ restricted «rabbi-yehudah-b-ilai» w l b := by
  rintro ⟨f,h⟩
  have x := h True False True
  have y := h True False False
  simp [restricted] at x y
  contradiction

end Talmud.BurdenContext
