import VerifiedTalmud.Catalog

namespace Talmud.FortifiedPrayer
open Catalog

/- SOURCE: Jerusalem Talmud Berakhot 9:4:1–2.
MODELING: Ben Azzai’s entry and exit each have a pair of prayers, compared with one each. Allow any completed visits and at most one ongoing visit. -/

def logCount (p : Person) (entered exited total : Nat) :=
 p=«shimon-b-azzai» ∧ exited≤entered ∧ entered≤exited+1 ∧ total=2*entered+2*exited

theorem completed (a b t : Nat) (h : logCount «shimon-b-azzai» a b t) : t/4=b := by
  simp [logCount] at h; omega

theorem ongoing (a b t : Nat) (h : logCount «shimon-b-azzai» a b t) : t%4=2 ↔ b<a := by
  simp [logCount] at h; omega

end Talmud.FortifiedPrayer
