import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sukkah 5:4:4. The objection juxtaposes Mikhal’s childlessness until death with Ithream’s birth to Eglah.
MODEL: Conditional on linking the names in the homily and assuming a birth by the day of death. Distinguish inclusive from exclusive endpoints.
-/
namespace Talmud.MikhalEndpoint
open Catalog

def birth (mother child : Person) (day last : Nat) :=
  mother = «eglah» ∧ child = «ithream» ∧ day ≤ last

def untilDay (mother : Person) (inclusive : Bool) (day last : Nat) :=
  mother = «mikhal» ∧ (if inclusive then last < day else last ≤ day)

theorem unique (d n : Nat) :
    (birth «eglah» «ithream» d n ∧ untilDay «mikhal» false d n) ↔ d=n := by
  simp [birth,untilDay]; omega

theorem impossible (n : Nat) :
    ¬ ∃ d, birth «eglah» «ithream» d n ∧ untilDay «mikhal» true d n := by
  rintro ⟨d,h,p⟩
  simp [birth,untilDay] at *
  omega

theorem forcesReading (n : Nat) (i : Bool) :
    (∃ d, birth «eglah» «ithream» d n ∧ untilDay «mikhal» i d n) ↔ i=false := by
  cases i
  · exact ⟨fun _ => rfl,fun _ => ⟨n,(unique n n).mpr rfl⟩⟩
  · simp [impossible]

end Talmud.MikhalEndpoint
