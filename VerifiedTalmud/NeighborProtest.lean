import VerifiedTalmud.Catalog

namespace Talmud.NeighborProtest
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 5:4:8.
MODELING: Use the attribution in the neighbor explanation, distinct from Idi’s wife interpretation. Record the catalog spelling of Qiris as a local name variant only. Model the stated sufficient condition for attribution, not an exhaustive liability rule. -/

def ground (p subject : Person) (able protested : Prop) :=
  p = «rebbi-qiris-from-irma» ∧ subject = «rabbi-elazar-b-azaryah» ∧ able ∧ ¬ protested
def wifeReading (p : Person) (wife : Prop) := p = «rebbi-idi-from-hotra» ∧ wife

theorem distinctExplanation (a protest : Prop) :
    (¬ ∀ wife : Prop,
      (wifeReading «rebbi-idi-from-hotra» wife ∨
        ground «rebbi-qiris-from-irma» «rabbi-elazar-b-azaryah» a protest) →
        wifeReading «rebbi-idi-from-hotra» wife) ↔ a ∧ ¬ protest := by
  simp only [ground,wifeReading,eq_self,true_and]
  constructor
  · grind
  · exact fun h u => u False (.inr h)

theorem insufficient (a : Prop) :
    (ground «rebbi-qiris-from-irma» «rabbi-elazar-b-azaryah» a False ∧
      ¬ ground «rebbi-qiris-from-irma» «rabbi-elazar-b-azaryah» a True) ↔ a := by
  simp [ground]

theorem inference (able protest attributed : Prop)
    (h : ground «rebbi-qiris-from-irma» «rabbi-elazar-b-azaryah» able protest → attributed)
    (no : ¬ attributed) :
    able → protest := by
  intro a
  exact Classical.byContradiction (fun p => no (h ⟨rfl,rfl,a,p⟩))

end Talmud.NeighborProtest
