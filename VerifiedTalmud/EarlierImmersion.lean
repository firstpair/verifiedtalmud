import VerifiedTalmud.Catalog

/-!
SOURCE: Nazir 44b:4. Rava reconciles the eighth and ninth day by distinguishing immersion dates. Compare Akiva’s answer to Tarfon at 44b:1–2.
MODEL: First eligible daylight date subject to shaving and to a sunset following immersion. No further delays.
-/
namespace Talmud.EarlierImmersion
open Catalog

def earliest (report : Person) (shave dip : Nat) :=
  if report = «rava» then max shave (dip+1) else shave

theorem sameDay (s d : Nat) :
    earliest «rava» s d = s ↔ d < s := by
  simp [earliest]; omega

theorem oneDay (s d : Nat) :
    earliest «rava» s d = s+1 ↔ s=d := by
  simp [earliest]; omega

theorem alternatives (d : Nat) (h : 7 ≤ d) (q : d ≤ 8) :
    (earliest «rava» 8 d = 8 ↔ d=7) ∧ (earliest «rava» 8 d = 9 ↔ d=8) := by
  simp [earliest]; omega

end Talmud.EarlierImmersion
