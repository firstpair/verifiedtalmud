import VerifiedTalmud.Catalog

namespace Talmud.JobAndAgency
open Catalog

/- SOURCE: Bava Batra 16a:12–13.
MODELING: Test the universal exemption Rava attributes to Job against the friends' reply about a countervailing resource. Qualifying the argument by the absence of that resource does not prove actual guilt. -/

def appeal (reporter speaker : Person) (created exempt : Prop) := reporter=rava ∧ speaker=«job-of-uz» ∧ (created → exempt)

def qualified (created : Prop) (remedy : Prop) (exempt : Prop) := created ∧ ¬remedy → exempt

theorem roomForJudgment (created : Prop) (remedy : Prop) (exempt : Prop) : qualified created remedy exempt ∧ ¬appeal rava «job-of-uz» created exempt ↔ created ∧ remedy ∧ ¬exempt := by
  unfold appeal qualified at *
  grind

theorem notAnOppositeVerdict (created : Prop) (remedy : Prop) (exempt : Prop) : created → remedy → qualified created remedy True ∧ qualified created remedy False ∧ (appeal rava «job-of-uz» created exempt ↔ exempt) := by
  unfold appeal qualified at *
  grind

end Talmud.JobAndAgency
