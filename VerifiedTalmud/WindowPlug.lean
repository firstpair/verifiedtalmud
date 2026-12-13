import VerifiedTalmud.Catalog

namespace Talmud.WindowPlug
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 17:7:1.
MODELING: Compare two different questions in the same Mishnah. Window closure for Eliezer requires attachment and suspension. Yose’s account of lifting covers requires a handle only for ground covers. Test the conjunction for independent objects. -/

def close (p : Option Person) (tied hanging : Prop) :=
  p=none ∨ (p=some Person.eliezer ∧ tied ∧ hanging)
def lift (p : Person) (ground handle : Prop) :=
  p=«rabbi-yose-b-chalafta» ∧ (ground → handle)

theorem difference (t h : Prop) :
    (close none t h ∧ ¬close (some Person.eliezer) t h) ↔ ¬t ∨ ¬h := by
  unfold close
  grind

theorem required (g : Prop) :
    (∀ h, lift «rabbi-yose-b-chalafta» g h) ↔ ¬g := by
  constructor
  · intro h
    simpa [lift] using h False
  · unfold lift
    grind

theorem both (t s g : Prop) :
    (∀ h, close (some Person.eliezer) t s ∧ lift «rabbi-yose-b-chalafta» g h) ↔
    t ∧ s ∧ ¬g := by
  constructor
  · intro h
    have z := h False
    unfold close lift at z
    grind
  · unfold close lift
    grind

end Talmud.WindowPlug
