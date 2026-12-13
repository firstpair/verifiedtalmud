import VerifiedTalmud.Catalog

namespace Talmud.AgeOverlap
open Catalog

/- SOURCE: Ketubot 40b:9–11.
MODELING: Model only the relation between two legal eligibility windows. The lower threshold for the sages precedes the end of minority, which precedes maturity. Use ordinal stage markers and the corrected reading of the baraita. -/

def fine (p : Option Person) (low endMinor mature t : Nat) :=
  (if p=some «rabbi-meir» then endMinor else low)≤t ∧ t<mature

theorem gap (l m a t : Nat) (h : m≤a) : (fine none l m a t ∧ ¬fine (some «rabbi-meir») l m a t) ↔ l≤t ∧ t<m := by
  simp [fine]; omega

theorem same (l m a : Nat) (h : l≤m) (k : m≤a) : (∀ t, fine none l m a t ↔ fine (some «rabbi-meir») l m a t) ↔ l=m := by
  simp [fine]
  constructor
  · intro f; specialize f l; omega
  · intro f t; omega

end Talmud.AgeOverlap
