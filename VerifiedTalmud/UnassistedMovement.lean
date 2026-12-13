import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yoma 5:1:7. Rabbi Yannai disqualifies motion by a non-priest. Rabbi Abba distinguishes spontaneous motion in response to the spilled-liquid objection.
MODEL: Hold the disputed motion spontaneous. Compare the proposed restriction to inward rolling with Rabbi Abba’s reply in defense of Rabbi Yannai. Test whether each answer accounts for the Mishnah’s validity, not a ruling on the converse.
-/
namespace Talmud.UnassistedMovement
open Catalog

def test (v : Person) (reply : Person) (inward outward broadReply : Prop) := v=«rabbi-yannai» ∧ reply=«rabbi-abba» ∧ (inward ∨ outward) ∧ ¬(inward ∧ outward) ∧ (broadReply ∨ inward)

theorem criterion (i o : Prop) :
    test «rabbi-yannai» «rabbi-abba» i o True ∧ ¬test «rabbi-yannai» «rabbi-abba» i o False ↔ o ∧ ¬i := by
  simp [test,«rabbi-yannai»,«rabbi-abba»] at * <;> grind

theorem boundary (i o : Prop) :
    (∀ broad : Prop, test «rabbi-yannai» «rabbi-abba» i o broad) ↔ i ∧ ¬o := by
  constructor
  · intro h
    have k := h False
    simp [test,«rabbi-yannai»,«rabbi-abba»] at k <;> grind
  · intro h broad
    simp [test,«rabbi-yannai»,«rabbi-abba»] <;> grind

end Talmud.UnassistedMovement
