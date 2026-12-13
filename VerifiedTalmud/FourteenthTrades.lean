import VerifiedTalmud.Catalog

namespace Talmud.FourteenthTrades
open Catalog

/- SOURCE: Jerusalem Talmud Pesachim 4:7:1–2.
MODELING: Separate Meir’s completion condition from the Sages’ list of permitted trades on the fourteenth. Compare the lists as licenses under otherwise fixed conditions. Do not infer that all authorities share Meir’s test. -/

inductive Trade where | tailoring | hair | laundry | shoes | other
open Trade

def base (t : Trade) := t = tailoring ∨ t = hair ∨ t = laundry
def extensionRule (p : Person) (t : Trade) :=
  base t ∨ (p = «rabbi-yose-b-yehudah» ∧ t = shoes)
def complete (p : Person) (prior need : Prop) :=
  p = «rabbi-meir» ∧ prior ∧ need

theorem added (t : Trade) :
    extensionRule «rabbi-yose-b-yehudah» t ∧ ¬ base t ↔ t = shoes := by
  cases t <;> simp [extensionRule,base]

theorem earlierWork (p n : Prop) :
    (complete «rabbi-meir» True n ∧ ¬ complete «rabbi-meir» p n) ↔ n ∧ ¬p := by
  simp [complete] <;> grind

theorem distinguish (p n : Prop) (t : Trade) :
    (extensionRule «rabbi-yose-b-yehudah» t ∧ ¬base t ∧ ¬complete «rabbi-meir» p n)
    ↔ t = shoes ∧ (¬p ∨ ¬n) := by
  have := added t
  unfold complete
  grind

end Talmud.FourteenthTrades
