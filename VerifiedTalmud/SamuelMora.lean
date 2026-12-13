import VerifiedTalmud.Catalog

/-!
SOURCE: Nazir 66a:10-11. Nehorai answers Yose’s fear reading by citing Samuel’s apprehension of Saul.
MODEL: Test the argument treating the vow as fulfilled and fear as excluding any human fear. The two proposed readings need not exhaust all possible lexical meanings.
-/
namespace Talmud.SamuelMora
open Catalog

def fearReading (view subject : Person) (fears : Person → Prop) :=
  view=«rabbi-yose-b-chalafta» ∧ subject=«samuel-(prophet)» ∧ ∀ p, ¬fears p

def objection (v : Person) (fears : Person → Prop) (p : Person) :=
  v=«rabbi-nehorai» ∧ fears p

theorem refute (f : Person → Prop) (h : objection «rabbi-nehorai» f «king-saul») :
    ¬fearReading «rabbi-yose-b-chalafta» «samuel-(prophet)» f := by
  intro k; exact k.2.2 _ h.2

theorem conditional (f : Person → Prop) (h : objection «rabbi-nehorai» f «king-saul») (n : Prop) :
    (fearReading «rabbi-yose-b-chalafta» «samuel-(prophet)» f ∨ n) ↔ n := by
  simp [refute f h]

end Talmud.SamuelMora
