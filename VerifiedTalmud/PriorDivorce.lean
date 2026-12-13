import VerifiedTalmud.Catalog

namespace Talmud.PriorDivorce
open Catalog

/- SOURCE: Jerusalem Talmud Ketubot 3:4:1–3.
MODELING: For a divorced claimant previously betrothed, track only the disputed fine, in common monetary units, assuming other qualifications. Akiva assigns it to her and Yose the Galilean denies it. -/

def receipt (p : Person) (n : Nat) := if p=Person.akiva then n else 0

theorem difference (n : Nat) : receipt Person.akiva n-receipt «rabbi-yose-hagelili» n=n := by
  have h : «rabbi-yose-hagelili» ≠ Person.akiva := by decide
  simp [receipt,h]

theorem raise (n k : Nat) : receipt «rabbi-yose-hagelili» (n+k)=receipt «rabbi-yose-hagelili» n ∧ receipt Person.akiva (n+k)=receipt Person.akiva n+k := by
  have h : «rabbi-yose-hagelili» ≠ Person.akiva := by decide
  simp [receipt,h]

end Talmud.PriorDivorce
