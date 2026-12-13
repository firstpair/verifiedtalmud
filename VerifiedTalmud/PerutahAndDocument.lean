import VerifiedTalmud.Catalog

namespace Talmud.PerutahAndDocument
open Catalog

/- SOURCE: Jerusalem Talmud Kiddushin 1:1:17.
MODELING: Assume the other legal conditions. Compare value as money with a valid betrothal document, including the low-value writing examples. -/

def money (value : Nat) (perutah : Nat) := perutah≤value

def eitherRoute (value : Nat) (perutah : Nat) (writing : Prop) := perutah≤value ∨ writing

theorem documentAlone (value : Nat) (perutah : Nat) (writing : Prop) : eitherRoute value perutah writing ∧ ¬money value perutah ↔ writing ∧ value<perutah := by
  unfold money eitherRoute at *
  grind

theorem oneunitGain (value : Nat) (perutah : Nat) (writing : Prop) : writing → (eitherRoute value perutah writing ∧ ¬money value perutah ∧ money (value+1) perutah ↔ value+1=perutah) := by
  unfold money eitherRoute at *
  grind

end Talmud.PerutahAndDocument
