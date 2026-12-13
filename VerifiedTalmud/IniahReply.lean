import VerifiedTalmud.Catalog

namespace Talmud.IniahReply
open Catalog
set_option autoImplicit false

/- Scope restriction, without choosing which quoted ruling to restrict.
    Positive and negative claims conflict only on common ground. -/
def limited (interpreter speaker : Person) (domain : Bool → Prop) :=
  interpreter = «rebbi-iniah» ∧ speaker = «rabbi-eliezer-b-hyrcanus» ∧
    ∀ b, domain b → b = true

def consistent (a b : Bool → Prop) :=
  ∃ rule : Bool → Prop, (∀ x, a x → rule x) ∧ (∀ x, b x → ¬rule x)

theorem criterion (a b : Bool → Prop) :
    consistent a b ↔ ∀ x, a x → ¬b x := by
  constructor
  · rintro ⟨r,u,v⟩ x ha hb
    exact v x hb (u x ha)
  · exact fun h => ⟨a,fun _ ha => ha,fun x hb ha => h x ha hb⟩

theorem distinct_domains (a b : Bool → Prop)
    (h : limited «rebbi-iniah» «rabbi-eliezer-b-hyrcanus» a)
    (other : ¬b true) : consistent a b := by
  apply (criterion a b).mpr
  intro x hx
  rw [h.2.2 x hx]
  exact other

theorem remaining_overlap (a b : Bool → Prop)
    (_h : limited «rebbi-iniah» «rabbi-eliezer-b-hyrcanus» a) (realized : a true) :
    consistent a b ↔ ¬b true := by
  exact ⟨fun h => (criterion a b).mp h true realized,distinct_domains a b _h⟩

end Talmud.IniahReply
