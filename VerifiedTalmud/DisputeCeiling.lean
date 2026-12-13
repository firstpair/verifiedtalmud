import VerifiedTalmud.Catalog

namespace Talmud.DisputeCeiling
open Catalog

/- SOURCE: Shabbat 14b:5–6.
MODELING: Rav Huna’s three founder disputes bound the number assignable to Hillel and Shammai themselves. Shmuel reports eighteen disputes before the decrees. Count distinct matters. This counting argument alone does not allocate every individual decree. -/

def limit (via a b : Person) (n : Nat) :=
  via=«rav-huna» ∧ a=Person.hillel ∧ b=Person.shammai ∧ n≤3
def total (via : Person) (n m : Nat) :=
  via=«shmuel-(amora)» ∧ n+m=18

theorem remainder (x y : Nat) (h : limit «rav-huna» Person.hillel Person.shammai x)
    (s : total «shmuel-(amora)» x y) : 15≤y ∧ y≤18 := by
  simp [limit] at h
  simp [total] at s
  omega

theorem attainable (y : Nat) :
    (∃ x, limit «rav-huna» Person.hillel Person.shammai x ∧ total «shmuel-(amora)» x y) ↔
    15≤y ∧ y≤18 := by
  constructor
  · rintro ⟨x,a,b⟩
    exact remainder x y a b
  · intro h
    exact ⟨18-y,by simp [limit,total]; omega⟩

end Talmud.DisputeCeiling
