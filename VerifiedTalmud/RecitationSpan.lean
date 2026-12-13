import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yoma 3:3:3. Simon in the name of Yehoshua ben Levi ends the measure at prostration. Abbahu extends it to the words of thanksgiving.
MODEL: Use positive recitation durations for the shared passage and the added phrase.
-/
namespace Talmud.RecitationSpan
open Catalog

def reaches (v : Person) (t first extra : Nat) :=
  if v=«rabbi-abahu» then first+extra≤t else first≤t

theorem window (a b t : Nat) :
    reaches «rabbi-yehoshua-b-levi» t a b ∧ ¬reaches «rabbi-abahu» t a b ↔ a≤t ∧ t<a+b := by
  simp [reaches,«rabbi-yehoshua-b-levi»,«rabbi-abahu»]

theorem shift (a b t : Nat) :
    reaches «rabbi-simon» t a b ↔ reaches «rabbi-abahu» (t+b) a b := by
  simp [reaches,«rabbi-simon»,«rabbi-abahu»]

end Talmud.RecitationSpan
