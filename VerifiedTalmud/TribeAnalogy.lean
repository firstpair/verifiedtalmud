import VerifiedTalmud.Catalog

namespace Talmud.TribeAnalogy
open Catalog
set_option autoImplicit false

/- Test whether a single tribal referent can support the word קהל. -/
def support (reporter subject : Person) (alone applied : Prop) :=
  reporter = «rebbi-benjamin-b-levi» ∧ subject = «benjamin» ∧ alone ∧ applied

def compatible (view : Person) (alone applied : Prop) :=
  view = «rabbi-yehudah-b-ilai» ∨ ¬(alone ∧ applied)

theorem separates (a b : Prop) :
    support «rebbi-benjamin-b-levi» «benjamin» a b ↔
    compatible «rabbi-yehudah-b-ilai» a b ∧ ¬compatible «rabbi-meir» a b := by
  simp [support,compatible, show «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» by decide]

def extensionBy (view : Person) (alone applied hall : Prop) :=
  compatible view alone applied ∧ hall

theorem limitation (a b : Prop)
    (h : support «rebbi-benjamin-b-levi» «benjamin» a b) :
    (∃ hall : Prop, ¬extensionBy «rabbi-yehudah-b-ilai» a b hall) ∧
    ¬compatible «rabbi-meir» a b := by
  exact ⟨⟨False,fun g => g.2⟩, ((separates a b).mp h).2⟩

end Talmud.TribeAnalogy
