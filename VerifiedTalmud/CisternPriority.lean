import VerifiedTalmud.Catalog

namespace Talmud.CisternPriority
open Catalog

/- SOURCE: Avodah Zarah 73a:9–12.
MODELING: The two contexts for Shmuel bar Yehuda’s report from Yohanan. Enough water means enough against the prohibited component alone. Hold that comparison fixed and do not infer a universal dilution ratio. -/

def succeeds (via source : Person) (onRavin enough first : Prop) :=
  via = «rav-shmuel-b-yehudah» ∧ source = «rabbi-yochanan-b-napacha» ∧
  enough ∧ (onRavin → first)

theorem difference (e f : Prop) :
    (succeeds «rav-shmuel-b-yehudah» «rabbi-yochanan-b-napacha» False e f ∧
     ¬ succeeds «rav-shmuel-b-yehudah» «rabbi-yochanan-b-napacha» True e f) ↔ e ∧ ¬ f := by
  simp [succeeds]
  <;> grind

theorem order (w x : Nat) (e r : Prop) (distinct : w ≠ x) :
    ¬ (succeeds «rav-shmuel-b-yehudah» «rabbi-yochanan-b-napacha» r e (w < x) ↔
      succeeds «rav-shmuel-b-yehudah» «rabbi-yochanan-b-napacha» r e (x < w)) ↔ r ∧ e := by
  simp [succeeds]
  <;> grind

theorem unchanged (r f : Prop) (water prohibited permitted : Nat) :
    succeeds «rav-shmuel-b-yehudah» «rabbi-yochanan-b-napacha» r
      (prohibited + permitted < water + permitted) f ↔
    succeeds «rav-shmuel-b-yehudah» «rabbi-yochanan-b-napacha» r (prohibited < water) f := by
  simp [succeeds]

end Talmud.CisternPriority
