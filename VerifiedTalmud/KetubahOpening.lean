import VerifiedTalmud.Catalog

namespace Talmud.KetubahOpening
open Catalog

/- SOURCE: Jerusalem Nedarim 9:5:1–2.
MODELING: Treat the ketubah amount as fixed before the release
of the vow. The estate is split between two brothers. Compare this
accounting with the separate question of directing the heirs. -/

def award (judge : Person) (debt paid : Nat) := judge = Person.akiva ∧ paid = debt

theorem proposedHalf (share debt : Nat) :
    (∃ pay, pay+pay = share ∧ award Person.akiva debt pay) ↔ share = 2*debt := by
  constructor
  · rintro ⟨_,h,_,rfl⟩
    omega
  · exact fun h => ⟨debt,by omega,rfl,rfl⟩

theorem shortfall (share debt extra : Nat) :
    (∃ pay, award Person.akiva debt pay ∧ pay ≤ share+extra) ↔ debt-share ≤ extra := by
  constructor
  · rintro ⟨_,⟨_,rfl⟩,h⟩
    omega
  · exact fun h => ⟨debt,⟨rfl,rfl⟩,by omega⟩

theorem reported (brother own pay keep : Nat)
    (a : brother+own = 800) (b : brother = own)
    (h : award Person.akiva 400 pay) (budget : pay+keep ≤ own) :
    keep = 0 ∧ pay = 200+200 := by
  unfold award at h
  omega

def direction (asker answerer : Person) (order : Prop) :=
  asker = «rebbi-manisha» ∧ answerer = «rebbi-abba-mari» ∧ ¬ order

theorem differentQuestions (d : Nat) (hd : 0 < d) :
    ¬ ∀ p order, award Person.akiva d p →
      direction «rebbi-manisha» «rebbi-abba-mari» order → (0 < p → order) := by
  intro h
  exact h d False ⟨rfl,rfl⟩ ⟨rfl,rfl,id⟩ hd

end Talmud.KetubahOpening
