import VerifiedTalmud.Catalog

namespace Talmud.MeasuringImplements
open Catalog
set_option autoImplicit false

inductive Purpose where
  | heifer | sota | measure
inductive Rope where
  | magag | netzer | flax
def designated (p : Person) (u : Purpose) (r : Rope) :=
  p = «rav-yosef-b-chiyya» ∧ match u, r with
    | .heifer, .magag | .sota, .netzer | .measure, .flax => True
    | _, _ => False

theorem cannotShare (u v : Purpose) (r : Rope)
    (a : designated «rav-yosef-b-chiyya» u r) (b : designated «rav-yosef-b-chiyya» v r) : u=v := by
  cases u <;> cases v <;> cases r <;> simp_all [designated]

theorem byExclusion (r : Rope) :
    (¬designated «rav-yosef-b-chiyya» .heifer r ∧ ¬designated «rav-yosef-b-chiyya» .sota r) ↔
      designated «rav-yosef-b-chiyya» .measure r := by
  cases r <;> simp [designated]

end Talmud.MeasuringImplements
