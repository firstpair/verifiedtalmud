import VerifiedTalmud.Catalog
/-! 59a:4–9. OBJECTION Model the years of leadership by a nonempty pair of periods. A peer in the first period suffices to defeat an all-years claim. -/
namespace Talmud.AllYears
open Catalog

def rivals : List (Person × Person) :=
  [(«king-saul»,«samuel-(prophet)»), («king-david»,«ira-the-jairite»), («king-solomon»,«shimei»), («hezekiah»,«shevna»), («ezra»,«nehemiah»)]
def uniqueThroughout (hasPeer : Person → Person → Bool → Prop) (p : Person) :=
  ∀ year q, hasPeer p q year → q = p

theorem earlierCounts (peer : Person → Person → Bool → Prop)
    (h : ∀ pair ∈ rivals, peer pair.1 pair.2 false) :
    ¬ uniqueThroughout peer «king-saul» ∧ ¬ uniqueThroughout peer «king-david» ∧
    ¬ uniqueThroughout peer «king-solomon» ∧ ¬ uniqueThroughout peer «hezekiah» ∧
    ¬ uniqueThroughout peer «ezra» := by
  have exclude (a b : Person) (m : (a,b) ∈ rivals) (d : b ≠ a) :
      ¬ uniqueThroughout peer a := fun k => d (k false b (h (a,b) m))
  exact ⟨exclude _ «samuel-(prophet)» (by decide) (by decide), exclude _ «ira-the-jairite» (by decide) (by decide),
    exclude _ «shimei» (by decide) (by decide), exclude _ «shevna» (by decide) (by decide),
    exclude _ «nehemiah» (by decide) (by decide)⟩

theorem distinguish :
    (rivals.map Prod.snd).Nodup ∧
    [«samuel-(prophet)»,«ira-the-jairite»,«shimei»,«shevna»,«nehemiah»] = rivals.map Prod.snd := by decide

def spans : List (Person × Person) := [(«moses»,«rabi»), («rabi»,«rav-ashi»)]

theorem commonEndpoint (p : Person) :
    ((«moses»,p) ∈ spans ∧ (p,«rav-ashi») ∈ spans) ↔ p = «rabi» := by
  simp [spans, show «moses» ≠ «rabi» by decide, show «rav-ashi» ≠ «rabi» by decide]

end Talmud.AllYears
