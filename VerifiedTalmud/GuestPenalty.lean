import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Eruvin 2:8:3. Resh Lakish answers the guest objection to Eliezer by invoking a penalty.
MODEL: Distinguish shared access after relinquishment from the individual disability of the forgetful resident.
-/
namespace Talmud.GuestPenalty
open Catalog

def access (v : Person) (shared culprit penalty : Prop) :=
  shared ∧ ¬(v=«rabbi-eliezer-b-hyrcanus» ∧ culprit ∧ penalty)

theorem contrast (s p : Prop) :
    (access «rabbi-eliezer-b-hyrcanus» s False p ∧ ¬access «rabbi-eliezer-b-hyrcanus» s True p) ↔
    s ∧ p := by
  simp [access] <;> grind

theorem noUniform (s : Prop) :
    ¬ (access «rabbi-eliezer-b-hyrcanus» s False False ∧
       ¬access «rabbi-eliezer-b-hyrcanus» s True False) := by
  simp [access]

end Talmud.GuestPenalty
