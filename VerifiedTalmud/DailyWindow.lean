import VerifiedTalmud.Catalog

namespace Talmud.DailyWindow
open Catalog

/- SOURCE: Pesachim 58b:11–12.
MODELING: Apply Rava's morning priority and Abaye's reading for peace offerings as strict constraints on distinct time slots. Test the proposed derivation independently of later replies. -/

def first (p : Person) (morning : Nat) (service : Nat) := p=rava ∧ morning<service

def last (p : Person) (service : Nat) (evening : Nat) := p=abaye ∧ service<evening

theorem roomForAnotherService (morning : Nat) (service : Nat) (evening : Nat) : first rava morning service → last abaye service evening → morning+2≤evening := by
  unfold first last at *
  grind

theorem uniqueMidpoint (morning : Nat) (service : Nat) (evening : Nat) : evening=morning+2 → (first rava morning service ∧ last abaye service evening ↔ service=morning+1) := by
  unfold first last at *
  grind

end Talmud.DailyWindow
