import VerifiedTalmud.Catalog

namespace Talmud.ShortCubit
open Catalog

/- SOURCE: Zevachim 62b:3.
MODELING: Yirmeya’s shortened unit and Yosef’s no-overhang requirement along one axis. Treat the shortening as strict, without assuming an amount. -/

def shorter (p : Person) (full : Nat) (logSize : Nat) := p=«rabbi-yirmeyah» ∧ logSize<full

def fits (p : Person) (full : Nat) (logSize : Nat) (offset : Nat) := p=«rav-yosef-b-chiyya» ∧ offset+logSize≤full

theorem permittedOffset (full : Nat) (logSize : Nat) : shorter «rabbi-yirmeyah» full logSize → fits «rav-yosef-b-chiyya» full logSize 1 := by
  unfold shorter fits at *
  grind

theorem slackBoundary (full : Nat) (logSize : Nat) (offset : Nat) : fits «rav-yosef-b-chiyya» full logSize offset → 0<offset → shorter «rabbi-yirmeyah» full logSize := by
  unfold shorter fits at *
  grind

end Talmud.ShortCubit
