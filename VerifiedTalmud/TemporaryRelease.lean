import VerifiedTalmud.Catalog

namespace Talmud.TemporaryRelease
open Catalog

/- SOURCE: Nedarim 44a:1–4.
MODELING: Lakish reads both clauses under Yosei. For a declaration limited to a term, test the interval before possession by either claimant. Both acquisition dates are hypothetical attempts within the term. Contrast the first clause’s policy restriction on general release without adding a duration for that restriction from the previous page. -/

def mayRetract (reader author : Person) (owner other day : Nat) := reader=«rabbi-shimon-b-lakish» ∧ author=«rabbi-yose-b-chalafta» ∧ day<owner ∧ day<other

theorem cutoff (o a d : Nat) : mayRetract «rabbi-shimon-b-lakish» «rabbi-yose-b-chalafta» o a d ↔ d<min o a := by
  simp [mayRetract]; omega

theorem later (o a d n : Nat) (h : a≤o) : mayRetract «rabbi-shimon-b-lakish» «rabbi-yose-b-chalafta» (o+n) a d ↔ mayRetract «rabbi-shimon-b-lakish» «rabbi-yose-b-chalafta» o a d := by
  unfold mayRetract at *
  grind

end Talmud.TemporaryRelease
