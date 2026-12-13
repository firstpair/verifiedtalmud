import VerifiedTalmud.Catalog

namespace Talmud.ArkListingPattern
open Catalog

/- SOURCE: Sanhedrin 108b:14.
MODELING: In Johanan's textual argument compare relative order of Noah, sons and wife in the two instructions, ignoring other entries and preserving only the supplied inequalities. -/

def entering (p : Person) (entryNoah : Nat) (entrySons : Nat) (entryWife : Nat) := p=«rabbi-yochanan-b-napacha» ∧ entryNoah<entrySons ∧ entrySons<entryWife

def leaving (p : Person) (exitNoah : Nat) (exitSons : Nat) (exitWife : Nat) := p=«rabbi-yochanan-b-napacha» ∧ exitNoah<exitWife ∧ exitWife<exitSons

theorem stablePriority (entryNoah : Nat) (entrySons : Nat) (entryWife : Nat) (exitNoah : Nat) (exitSons : Nat) (exitWife : Nat) : entering «rabbi-yochanan-b-napacha» entryNoah entrySons entryWife → leaving «rabbi-yochanan-b-napacha» exitNoah exitSons exitWife → entryNoah<entryWife ∧ exitNoah<exitSons ∧ ¬(entryWife<entrySons) ∧ ¬(exitSons<exitWife) := by
  unfold entering leaving at *
  grind

theorem notAUniformShift (entryNoah : Nat) (entrySons : Nat) (entryWife : Nat) (exitNoah : Nat) (exitSons : Nat) (exitWife : Nat) : entering «rabbi-yochanan-b-napacha» entryNoah entrySons entryWife → leaving «rabbi-yochanan-b-napacha» exitNoah exitSons exitWife → ∀ n, entrySons+n=exitSons → entryWife+n≠exitWife := by
  unfold entering leaving at *
  grind

end Talmud.ArkListingPattern
