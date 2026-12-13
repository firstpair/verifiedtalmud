import VerifiedTalmud.Catalog

namespace Talmud.PublicSong
open Catalog

/- SOURCE: Jerusalem Talmud Shekalim 8:4:3.
MODELING: Compare the proposal attributed to Jeremiah to the response distinguishing public notice from frequency. Use the conventional Palestinian amora identification for the unqualified Yose. True denotes New Moon priority. The parameter controls whether publicity changes song priority, keeping the Sabbath more frequent. -/

def first (p : Person) (song publicity : Prop) :=
  publicity ∧ (song ∨ p = «rabbi-yirmeyah»)

theorem split (s a : Prop) :
    (first «rabbi-yirmeyah» s a ∧ ¬first «rabbi-yose-b-zevida» s a) ↔ a ∧ ¬s := by
  have h : «rabbi-yose-b-zevida» ≠ «rabbi-yirmeyah» := by decide
  unfold first
  grind

theorem transfer (a : Prop) :
    (first «rabbi-yose-b-zevida» True a → first «rabbi-yose-b-zevida» False a)
      ↔ ¬a := by
  have h : «rabbi-yose-b-zevida» ≠ «rabbi-yirmeyah» := by decide
  simp [first,h]

theorem songAlone :
    ¬∃ f : Prop → Prop, ∀ p, f (first p True True) ↔ first p False True := by
  rintro ⟨f,h⟩
  have a := h «rabbi-yirmeyah»
  have b := h «rabbi-yose-b-zevida»
  have k : «rabbi-yose-b-zevida» ≠ «rabbi-yirmeyah» := by decide
  simp [first,k] at a b
  contradiction

end Talmud.PublicSong
