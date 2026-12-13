import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yevamot 14:6:1-2. The hearing survivor has two options. A deaf survivor has one and the discussion also distinguishes teruma entitlement.
MODEL: Tally independent files by surviving brother, and count choices rather than actions taken.
-/
namespace Talmud.SurvivingBrotherOptions
open Catalog

def options (hearing deaf files paths : Nat) := files=hearing+deaf ∧ paths=2*hearing+deaf

theorem criterion (h d f p : Nat) (a : options h d f p) :
    p-f=h ∧ 2*f-p=d := by
  simp [options] at * <;> grind

theorem boundary (h d f p : Nat) (k : Nat) (a : options h d f p) :
    options (h+k) (d-k) f (p+k) ↔ k≤d := by
  simp [options] at * <;> grind

end Talmud.SurvivingBrotherOptions
