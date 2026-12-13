import VerifiedTalmud.Catalog

namespace Talmud.GrainGift
open Catalog

/- SOURCE: Jerusalem Talmud Beitzah 1:11:1.
MODELING: Within the listed produce gifts compare grain to the accepted goods. Count individually sendable units under the anonymous clause and Simeon’s exception without attributing the schools to their founders. -/

def sendable (p : Option Person) (total grain : Nat) :=
  if p=some «shimon-bar-yochai» then total else total-grain

theorem recover (n g : Nat) (h : g≤n) : sendable (some «shimon-bar-yochai») n g - sendable none n g = g := by
  simp [sendable] <;> omega

theorem pledge (n g k : Nat) : (k≤sendable (some «shimon-bar-yochai») n g ∧ sendable none n g < k) ↔ k≤n ∧ n<g+k ∧ 0<k := by
  simp [sendable] <;> omega

end Talmud.GrainGift
