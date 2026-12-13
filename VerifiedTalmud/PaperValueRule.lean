import VerifiedTalmud.Catalog

namespace Talmud.PaperValueRule
open Catalog

/- SOURCE: Kiddushin 48a:5.
MODELING: Meir's negative verdict and the reported positive verdict supply two comparison points for the Sages' paper-value test. Leave the kind of document unresolved. -/

def negative (p : Person) (recognized : Prop) := p=«rabbi-meir» ∧ ¬recognized

def assess (worth : Nat) (minimum : Nat) (recognized : Prop) := recognized ↔ minimum≤worth

theorem sharedRejection (worth : Nat) (minimum : Nat) (recognized : Prop) : assess worth minimum recognized ∧ negative «rabbi-meir» recognized ↔ ¬recognized ∧ worth<minimum := by
  unfold negative assess at *
  grind

theorem leastIncrease (worth : Nat) (minimum : Nat) (recognized : Prop) : assess worth minimum recognized → negative «rabbi-meir» recognized → ∀ n, (assess (worth+n) minimum True ↔ minimum-worth≤n) := by
  unfold negative assess at *
  grind

end Talmud.PaperValueRule
