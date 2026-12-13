import VerifiedTalmud.Catalog

namespace Talmud.TwentiethYear
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 10:8:4.
MODELING: Compare Shmuel and Rav on retroactive legal status exactly at twenty. Restrict to the given sign and the years relevant to the discussion. No biological inference. -/

def twentiethYear (p : Person) (age : Nat) :=
 (p=«shmuel-(amora)» ∧ (age≤20)) ∨ (p=rav ∧ (age<20))

theorem contrast (age : Nat) : twentiethYear «shmuel-(amora)» age ∧ ¬twentiethYear rav age ↔ age=20 := by
  have ne : «shmuel-(amora)» ≠ rav := by decide
  unfold twentiethYear; grind

theorem intersection (age : Nat) : ¬twentiethYear «shmuel-(amora)» age ∧ ¬twentiethYear rav age ↔ 20<age := by
  have ne : «shmuel-(amora)» ≠ rav := by decide
  unfold twentiethYear; grind

end Talmud.TwentiethYear
