import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 97a:8-11. Yoḥanan reports Shimon ben Yehotzadak’s parallel classification. Pappa answers the drawing objection with a cow drinking each batch.
MODEL: Unintended rainwater only. Wine or deliberate handling makes the liquid effective here. Distinguish pouring from drawing as separate grounds.
-/
namespace Talmud.RainwaterTransfer
open Catalog

def effective (v : Person) (wine pour draw : Prop) :=
  v=«rabbi-shimon-b-yehotsadak» ∧ (wine ∨ pour ∨ draw)

theorem requiresBoth (p d : Prop) :
    (∀ w, effective «rabbi-shimon-b-yehotsadak» w p d ↔ w) ↔ ¬p ∧ ¬d := by
  constructor
  · intro h; have k:=h False; simp [effective] at k; grind
  · intro h w; simp [effective,h.1,h.2]

theorem cow (w p : Prop) :
    effective «rabbi-shimon-b-yehotsadak» w p True ∧ ¬effective «rabbi-shimon-b-yehotsadak» w p False ↔ ¬w ∧ ¬p := by
  simp [effective] <;> grind

end Talmud.RainwaterTransfer
