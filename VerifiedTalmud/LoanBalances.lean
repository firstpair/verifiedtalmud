import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Metzia 5:1:1–6.
MODEL: Separate collection of a loan, deduction of a stated premium,
and liability for occupancy. Compare balances in one monetary unit.
Netting opposing payments is an accounting identity only.
-/

namespace Talmud.LoanBalances
open Catalog

def collectible (teacher : Person) (principal premium : Nat) : Nat :=
  if teacher = «rabbi-meir» ∧ 0 < premium then 0 else principal

theorem disputedPrincipal (p i : Nat) :
    collectible «rabbi-meir» p i < p ↔ 0 < p ∧ 0 < i := by
  simp [collectible]
  split <;> omega

def document (teacher : Person) (face premium amount : Nat) : Prop :=
  teacher = «rabbi-yochanan-b-napacha» ∧ amount + premium = face

theorem difference (p i a : Nat) (hi : 0 < i)
    (h : document «rabbi-yochanan-b-napacha» (p+i) i a) :
    a - collectible «rabbi-meir» p i = p ∧ a = p := by
  simp [document,collectible,hi] at *
  omega

theorem noCrossDeduction (p q i a : Nat)
    (h : document «rabbi-yochanan-b-napacha» (p+i) i a) :
    a + q = p + q ∧ (a + (q-i) < p + q ↔ 0 < i ∧ 0 < q) := by
  unfold document at h
  omega

/-- Treat fair rent and principal as independent debts. -/
def settle (judge : Person) (principal rent toLender toOwner : Nat) : Prop :=
  judge = «rebbi-abba-b-mina» ∧
  toLender + rent = toOwner + principal ∧ (toLender = 0 ∨ toOwner = 0)

theorem exactOffset (p r x y : Nat) :
    settle «rebbi-abba-b-mina» p r x y ↔ x = p-r ∧ y = r-p := by
  simp [settle]
  omega

theorem fullRent (p r x y : Nat) (h : settle «rebbi-abba-b-mina» p r x y) :
    (x = p ∧ y = 0) ↔ r = 0 := by
  unfold settle at h
  omega

theorem hiddenBenefit (p r q x y a b : Nat) (hq : q ≤ r)
    (h : settle «rebbi-abba-b-mina» p r x y)
    (k : settle «rebbi-abba-b-mina» p q a b) :
    (a-x)+(y-b) = r-q := by
  unfold settle at h k
  omega

def noLoser (teacher : Person) (price market : Nat) : Prop :=
  teacher = «rebbi-abba-b-kahana» ∧ ¬ (price < market) ∧ ¬ (market < price)

theorem commonPrice (x y : Nat) :
    (∃ p, noLoser «rebbi-abba-b-kahana» p x ∧ noLoser «rebbi-abba-b-kahana» p y) ↔
    x = y := by
  constructor
  · rintro ⟨_,⟨_,_,_⟩,⟨_,_,_⟩⟩
    omega
  · rintro rfl
    exact ⟨x,by simp [noLoser]⟩

end Talmud.LoanBalances
