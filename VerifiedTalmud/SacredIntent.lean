import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Kiddushin 2:7:1,8. Model two classes of property, excluding the
separate case of a sacrificial share. Keep betrothal, release from sacred
status and exposure to the additional fifth and offering distinct.
-/

namespace Talmud.SacredIntent
open Catalog

def effective (sage : Person) (temple deliberate : Prop) :=
  (sage = «rabbi-meir» ∧ temple ∧ deliberate) ∨
  (sage = «rabbi-yehudah-b-ilai» ∧
    ((¬temple ∧ deliberate) ∨ (temple ∧ ¬deliberate)))

theorem agreement (t d : Prop) :
    (effective «rabbi-meir» t d ↔ effective «rabbi-yehudah-b-ilai» t d) ↔
    ¬t ∧ ¬d := by
  simp [effective, «rabbi-meir», «rabbi-yehudah-b-ilai»]
  grind

theorem neverBoth (t d : Prop) :
    ¬(effective «rabbi-meir» t d ∧ effective «rabbi-yehudah-b-ilai» t d) := by
  simp [effective, «rabbi-meir», «rabbi-yehudah-b-ilai»]
  grind

theorem swappingIndistinguishable (t d : Prop) (judge : Person) :
    effective judge t d ↔ effective judge d t := by
  unfold effective
  grind

theorem onlyAmbiguity (t d x y : Prop) :
    ((effective «rabbi-meir» t d ↔ effective «rabbi-meir» x y) ∧
     (effective «rabbi-yehudah-b-ilai» t d ↔ effective «rabbi-yehudah-b-ilai» x y)) ↔
    (((t ↔ x) ∧ (d ↔ y)) ∨ ((t ↔ y) ∧ (d ↔ x))) := by
  simp [effective, «rabbi-meir», «rabbi-yehudah-b-ilai»]
  grind

def distinction (source : Person) (released additional : Prop) :=
  source = «rebbi-pedaiah» ∧ released ∧ ¬additional

theorem releaseDoesNotSettle (release extra : Prop)
    (h : distinction «rebbi-pedaiah» release extra) :
    release ∧ ¬extra ∧
    effective «rabbi-meir» True True ∧ ¬effective «rabbi-yehudah-b-ilai» True True := by
  refine ⟨h.2.1,h.2.2,?_⟩
  simp [effective, «rabbi-meir», «rabbi-yehudah-b-ilai»]

end Talmud.SacredIntent
