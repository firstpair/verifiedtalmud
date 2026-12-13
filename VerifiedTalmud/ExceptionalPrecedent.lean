import VerifiedTalmud.Catalog

namespace Talmud.ExceptionalPrecedent
open Catalog

/- SOURCE: Jerusalem Talmud Eruvin 9:1:5.
MODELING: Compare Rabbi Yehuda's cited practice and the response excluding times of persecution as proof. Model evidentiary force only, not the underlying permission. -/

def offered (p : Person) (practiced : Prop) (unchallenged : Prop) := p=«rabbi-yehudah-b-ilai» ∧ practiced ∧ unchallenged

def usable (practiced : Prop) (unchallenged : Prop) (persecution : Prop) := practiced ∧ unchallenged ∧ ¬persecution

theorem rejectedPrecedent (practiced : Prop) (unchallenged : Prop) (persecution : Prop) : offered «rabbi-yehudah-b-ilai» practiced unchallenged ∧ ¬usable practiced unchallenged persecution ↔ persecution ∧ practiced ∧ unchallenged := by
  unfold offered usable at *
  grind

theorem silenceInsufficient (practiced : Prop) (unchallenged : Prop) : unchallenged → (usable practiced unchallenged False ∧ ¬usable practiced unchallenged True ↔ offered «rabbi-yehudah-b-ilai» practiced unchallenged) := by
  unfold offered usable at *
  grind

end Talmud.ExceptionalPrecedent
