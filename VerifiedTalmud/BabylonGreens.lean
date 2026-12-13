import VerifiedTalmud.Catalog

namespace Talmud.BabylonGreens
open Catalog

/- SOURCE: Eruvin 28a:11–12.
MODELING: Date the permissive green-grain teaching after Rav’s arrival in Babylonia. Use strict chronological order without asserting a historical date. -/

def babylonGreens (p : Person) (earlier : Nat) (arrival : Nat) (later : Nat) := p=rav ∧ (earlier<arrival ∧ arrival<later)

theorem criterion (earlier : Nat) (arrival : Nat) (later : Nat) (h : babylonGreens rav earlier arrival later) : earlier+2≤later := by
  unfold babylonGreens at *
  grind

theorem consequence (earlier : Nat) (arrival : Nat) (later : Nat) (h : later=earlier+2) : babylonGreens rav earlier arrival later ↔ arrival=earlier+1 := by
  unfold babylonGreens at *
  grind

end Talmud.BabylonGreens
