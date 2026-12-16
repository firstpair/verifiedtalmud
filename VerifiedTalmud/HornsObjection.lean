import VerifiedTalmud.CatalogAdditions

namespace Talmud.HornsObjection
open Catalog
set_option autoImplicit false

def objection (p : Person) (i r e : Prop) := p=«rav-sheshet» ∧ ((i → e) ∧ (r → ¬e))

-- The two titles and the priest are roles as listed in this exposition.
def report (transmitter teacher : Person) (figures : List Person) :=
  transmitter = «rabbi-chana-b-bizna» ∧ teacher = «rabbi-shimon-hasida» ∧
  figures = [«messiah-ben-david-sukkah», «messiah-ben-yosef-sukkah», «elijah», «righteous-priest-sukkah»] ∧ figures.length = 4 ∧ figures.Nodup

theorem separate (i r e : Prop) (h : objection «rav-sheshet» i r e) (k : r) : ¬i ∧ ¬e := by
  unfold objection at *
  grind

theorem reply (i r : Prop) :
    report «rabbi-chana-b-bizna» «rabbi-shimon-hasida»
      [«messiah-ben-david-sukkah», «messiah-ben-yosef-sukkah», «elijah», «righteous-priest-sukkah»] ∧
    ((objection «rav-sheshet» i r False ∧ r) ↔ ¬i ∧ r) := by
  refine ⟨by unfold report; decide, ?_⟩
  unfold objection at *
  grind

end Talmud.HornsObjection
