import VerifiedTalmud.Catalog
/-! 16b:3. The passage leaves the pairing anonymous. Preserve both permutations of the two explanations. -/
namespace Talmud.TarmodReasons
open Catalog

def assignment (t : Person) (servants daughters : Prop) :=
  t = «rabbi-yochanan-b-napacha» ∧ (servants ↔ ¬ daughters)

theorem both : assignment «rabbi-yochanan-b-napacha» True False ∧ assignment «rabbi-yochanan-b-napacha» False True := by
  simp [assignment]

theorem swap (a b : Prop) : assignment «rabbi-yochanan-b-napacha» a b ↔ assignment «rabbi-yochanan-b-napacha» b a := by
  simp [assignment]
  grind

theorem complement (s d e : Prop) (h : assignment «rabbi-yochanan-b-napacha» s d) (k : assignment «rabbi-yochanan-b-napacha» s e) : d ↔ e := by
  unfold assignment at h k
  grind

end Talmud.TarmodReasons
