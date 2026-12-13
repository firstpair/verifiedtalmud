import VerifiedTalmud.Catalog

namespace Talmud.OutlastingWork
open Catalog

/- SOURCE: Megillah 14a:19.
MODELING: Yehuda bar Menashya’s homily contrasts two strict outlasting relations. Require asymmetry, not a finite lifespan for the divine. -/

def human (p : Person) (workLonger : Prop) := p=«rebbi-yudan-b-rebbi-menashe» ∧ workLonger

def divine (makerLonger : Prop) := makerLonger

theorem cannotCoincide (makerLonger : Prop) (workLonger : Prop) : (workLonger → ¬makerLonger) → human «rebbi-yudan-b-rebbi-menashe» workLonger → ¬divine makerLonger := by
  unfold human divine at *
  grind

theorem equalityGap  : ¬human «rebbi-yudan-b-rebbi-menashe» False ∧ ¬divine False := by
  unfold human divine at *
  grind

end Talmud.OutlastingWork
