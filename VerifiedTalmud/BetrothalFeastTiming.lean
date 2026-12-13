import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Ketubot 1:1:7. The Friday restriction concerns the feast and Shmuel’s permission on the Ninth of Av is defended by distinguishing prayer from permanence.
MODEL: Compare two blocked inferences. A Friday betrothal b must omit the feast f and a competing match gained by prayer p must not persist e on the explanation offered. No calendar intersection is assumed.
-/
namespace Talmud.BetrothalFeastTiming
open Catalog

def test (v w : Person) (b f p e : Prop) := v=«rabbi-yaakov-b-idi» ∧ w=«shmuel-(amora)» ∧ ((b → ¬f) ∧ (p → ¬e))

theorem criterion (b f p e : Prop) (q : test «rabbi-yaakov-b-idi» «shmuel-(amora)» b f p e) (h : b ∧ p) :
    ¬f ∧ ¬e := by
  simp [test,«rabbi-yaakov-b-idi»,«shmuel-(amora)»] at * <;> grind

theorem boundary (f e : Prop) :
    test «rabbi-yaakov-b-idi» «shmuel-(amora)» True f True e ↔ test «rabbi-yaakov-b-idi» «shmuel-(amora)» True f False True ∧ test «rabbi-yaakov-b-idi» «shmuel-(amora)» False True True e := by
  simp [test,«rabbi-yaakov-b-idi»,«shmuel-(amora)»] at * <;> grind

end Talmud.BetrothalFeastTiming
