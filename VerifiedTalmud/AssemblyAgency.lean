import VerifiedTalmud.Catalog

namespace Talmud.AssemblyAgency
open Catalog

/- SOURCE: Kiddushin 41b:5–6.
MODELING: Use Joshua ben Korha's comparison of a collective attribution with one acting individual. Represented counts participants without personal performance, not a rule for other domains. -/

def record (p : Person) (assembly : Nat) (actors : Nat) := p=«rabbi-yehoshua-b-korha» ∧ actors=1 ∧ actors<assembly

theorem representationNeeded (assembly : Nat) (actors : Nat) : record «rabbi-yehoshua-b-korha» assembly actors → 0<assembly-actors := by
  unfold record at *
  grind

theorem strictMajority (assembly : Nat) (actors : Nat) : record «rabbi-yehoshua-b-korha» assembly actors → (actors<assembly-actors ↔ 3≤assembly) := by
  unfold record at *
  grind

end Talmud.AssemblyAgency
