import VerifiedTalmud.Catalog

namespace Talmud.InterruptedStage
open Catalog

/- SOURCE: Jerusalem Talmud Yoma 5:7:1.
MODELING: Model work remaining after an interruption inside one stage. The anonymous ruling restarts only the current stage. Eleazar and Simeon resume, preserving the completed part. All counts use individual actions. -/

def remaining (p : Option Person) (size done later : Nat) :=
  if p=none then size+later else size-done+later

theorem saving (s d l : Nat) (h : d<s) :
    remaining none s d l - remaining (some «shimon-bar-yochai») s d l = d := by
  simp [remaining]
  omega

theorem coincidence (s d l : Nat) (h : d<s) :
    (remaining (some «rabbi-elazar-b-shamua») s d l = remaining none s d l) ↔ d=0 := by
  simp [remaining]
  omega

theorem localOnly (s d l n : Nat) :
    remaining (some «shimon-bar-yochai») s d (l+n) =
    remaining (some «rabbi-elazar-b-shamua») s d l + n := by
  simp [remaining]
  omega

end Talmud.InterruptedStage
