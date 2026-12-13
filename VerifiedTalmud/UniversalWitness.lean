import VerifiedTalmud.Catalog

namespace Talmud.UniversalWitness
open Catalog

/- SOURCE: Megillah 11a:3.
MODELING: Formalize Yohanan’s all-ends reading over a finite partition of regions. Count awareness, independent of the English explanation by letters. -/

def account (p : Person) (regions : Nat) (reached : Nat) (missed : Nat) := p=«rabbi-yochanan-b-napacha» ∧ regions=reached+missed

theorem universalScope (regions : Nat) (reached : Nat) (missed : Nat) : account «rabbi-yochanan-b-napacha» regions reached missed → (regions=reached ↔ missed=0) := by
  unfold account at *
  grind

theorem substantialCoverageInsufficient (reached : Nat) : 0<reached → account «rabbi-yochanan-b-napacha» (reached+1) reached 1 ∧ reached≠reached+1 := by
  unfold account at *
  grind

end Talmud.UniversalWitness
