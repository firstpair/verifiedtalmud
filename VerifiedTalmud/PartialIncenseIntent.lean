import VerifiedTalmud.Catalog
/-! 42b:9–10. DISPUTE At the level of the two components in the quoted teaching, set aside the ensuing question about sequence. -/
namespace Talmud.PartialIncenseIntent
open Catalog

def sufficient (p : Option Person) (handful incense : Prop) :=
  if p = some «rabbi-meir» then handful ∨ incense else handful ∧ incense

theorem split (a b : Prop) :
    (sufficient (some «rabbi-meir») a b ∧ ¬sufficient none a b) ↔ (a ∧ ¬b) ∨ (b ∧ ¬a) := by
  simp [sufficient]; grind

theorem exchange (a b : Prop) :
    sufficient (some «rabbi-meir») a b ↔ sufficient (some «rabbi-meir») b a := by simp [sufficient,or_comm]

end Talmud.PartialIncenseIntent
