import VerifiedTalmud.Catalog

namespace Talmud.ExaminedPath
open Catalog
set_option autoImplicit false

/-! DISPUTE 25b:7–11. Keep the older man's analogy distinct from
the two original claims. The opposing speaker is Rabba bar Ulla. -/
inductive View where | reported (p : Person) | rabbaBarUlla
structure Status where
  sacredBarrel : Prop
  ordinaryBarrel : Prop
  paschal : Prop
  after : Prop

def transfer (v : View) (s : Status) :=
  match v with
  | .reported p => p = «ulla» ∧ (s.paschal → s.after)
  | .rabbaBarUlla => s.paschal → ¬s.after

def barrel (s : Status) := s.sacredBarrel → s.ordinaryBarrel

theorem disagreement (s : Status) :
    (transfer (.reported «ulla») s ∧ transfer .rabbaBarUlla s) ↔ ¬s.paschal := by
  simp [transfer]
  grind

theorem analogy_requires_bridge :
    ∃ s, barrel s ∧ s.sacredBarrel ∧ s.paschal ∧
      transfer .rabbaBarUlla s ∧ ¬transfer (.reported «ulla») s := by
  exact ⟨⟨True,True,True,False⟩,by simp [barrel,transfer]⟩

theorem one_way_bridge (s : Status) (h : barrel s)
    (a : s.paschal → s.sacredBarrel) (b : s.ordinaryBarrel → s.after) :
    transfer (.reported «ulla») s :=
  ⟨rfl, fun p => b (h (a p))⟩

theorem both_links_needed :
    (∃ s, barrel s ∧ (s.paschal → s.sacredBarrel) ∧ ¬transfer (.reported «ulla») s) ∧
    (∃ s, barrel s ∧ (s.ordinaryBarrel → s.after) ∧ ¬transfer (.reported «ulla») s) := by
  exact ⟨⟨⟨True,True,True,False⟩, by simp [barrel,transfer]⟩,
         ⟨⟨False,False,True,False⟩, by simp [barrel,transfer]⟩⟩

end Talmud.ExaminedPath
