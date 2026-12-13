import VerifiedTalmud.Catalog

namespace Talmud.BathhouseRent
open Catalog

/- SOURCE: Jerusalem Talmud Bava Metzia 8:8:1–2.
MODELING: The Hebrew awards the extra month to the tenant under an annual lease and to the landlord under a monthly lease. The cached English reverses those parties. Model the Sepphoris mixed wording at the middle of the extra month as in Samuel. Prices in half-units. -/

def split (a b : Person) (monthly extra : Nat) :=
  a = «rabban-shimon-b-gamliel-(ii)» ∧ b = «rabbi-yose-b-chalafta» ∧ 2*extra = monthly

def middle (p : Person) (days elapsed : Nat) :=
  p = «shmuel-(amora)» ∧ 2*elapsed = days

theorem midpoint (m e : Nat) (h : split «rabban-shimon-b-gamliel-(ii)» «rabbi-yose-b-chalafta» m e) :
    2*(12*m+e) = 12*m + 13*m := by
  unfold split at h
  omega

theorem lastClause (m e : Nat) (h : split «rabban-shimon-b-gamliel-(ii)» «rabbi-yose-b-chalafta» m e) :
    12*m+e = 13*m ↔ m = 0 := by
  unfold split at h
  omega

theorem whenClaimed (d t : Nat) (h : middle «shmuel-(amora)» d t) (pos : 0 < d) :
    0 < t ∧ t < d ∧ d-t = t := by
  unfold middle at h
  omega

theorem sepphoris (e : Nat) (h : split «rabban-shimon-b-gamliel-(ii)» «rabbi-yose-b-chalafta» 2 e) :
    24 + e = 25 := by
  unfold split at h
  omega

end Talmud.BathhouseRent
