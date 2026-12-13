import VerifiedTalmud.Catalog

namespace Talmud.PathAndField
open Catalog

/- SOURCE: Jerusalem Talmud Kiddushin 1:3:5.
MODELING: Consider the portion traversed. Keep an independent act of possession available in either account. Follow the explicit Eliezer attribution in the cited teaching. -/

def walking (p : Person) (walked : Prop) (possession : Prop) := p=Person.eliezer ∧ (walked ∨ possession)

def sages (path : Prop) (walked : Prop) (possession : Prop) := possession ∨ (path ∧ walked)

theorem fieldDisagreement (path : Prop) (walked : Prop) (possession : Prop) : walking Person.eliezer walked possession ∧ ¬sages path walked possession ↔ walked ∧ ¬path ∧ ¬possession := by
  unfold walking sages at *
  grind

theorem changingTheProperty (walked : Prop) (possession : Prop) : ¬(sages True walked possession ↔ sages False walked possession) ↔ walking Person.eliezer walked possession ∧ ¬possession := by
  unfold walking sages at *
  grind

end Talmud.PathAndField
