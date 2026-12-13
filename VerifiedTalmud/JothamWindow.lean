import VerifiedTalmud.Catalog

namespace Talmud.JothamWindow
open Catalog
set_option autoImplicit false

/- Times are offsets from the start of the confirmed period. -/
def chronology (father son : Person) (born lag span : Nat) :=
  father = «uzziah» ∧ son = «yotam» ∧ born < span ∧ lag ≤ born

theorem event_window (b l s : Nat) (h : chronology «uzziah» «yotam» b l s) :
    ∃ t, t + l = b ∧ t < s ∧ l < s := by
  obtain ⟨_,_,hb,hl⟩ := h
  exact ⟨b-l,by omega⟩

theorem birth_insufficient (lag span : Nat) (h : 0 < lag) (k : 0 < span) :
    ∃ born, born < span ∧ ¬chronology «uzziah» «yotam» born lag span :=
  ⟨0,k,fun hc => by have := hc.2.2.2; omega⟩

theorem exclusion (b l s : Nat) (h : chronology «uzziah» «yotam» b l s)
    (lawful : Nat → Prop) (premise : ∀ t, t + l = b → lawful t) :
    ¬∀ t, t < s → ¬lawful t := by
  obtain ⟨t,eq,ht,_⟩ := event_window b l s h
  exact fun ban => ban t ht (premise t eq)

end Talmud.JothamWindow
