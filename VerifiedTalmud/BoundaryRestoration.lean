import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Challah 2:1:1,7–8.
MODEL: Compare two proposed extents. Use predicates on places, not
numerical areas. A brief tenure is independent evidence, not a map.
-/

namespace Talmud.BoundaryRestoration
open Catalog

abbrev Covers {α : Type} (a b : α → Prop) := ∀ x, a x → b x

def restoration {α : Type} (early late : Person) (a b : α → Prop) :=
  early = «joshua» ∧ late = «yerovam-(son-of-jehoash)» ∧ Covers a b

theorem strongerReading {α : Type} (a b : α → Prop)
    (h : restoration «joshua» «yerovam-(son-of-jehoash)» a b) :
    (∃ x, b x ∧ ¬ a x) ↔ a ≠ b := by
  constructor
  · rintro ⟨x,hb,ha⟩ rfl
    exact ha hb
  · intro ne
    apply Classical.byContradiction
    intro no
    apply ne
    funext x
    exact propext ⟨h.2.2 x,fun k => Classical.byContradiction fun n => no ⟨x,k,n⟩⟩

def brief {α : Type} (witness reader : Person) (b durable : α → Prop) :=
  witness = «rebbi-sidor» ∧ reader = «rabbi-mana-(i)» ∧ ∃ x, b x ∧ ¬ durable x

theorem bridgeNeeded {α : Type} (a b durable : α → Prop)
    (k : brief «rebbi-sidor» «rabbi-mana-(i)» b durable)
    (prior : Covers a durable) : ∃ x, b x ∧ ¬ a x := by
  obtain ⟨_,_,x,h,e⟩ := k
  exact ⟨x,h,fun t => e (prior x t)⟩

theorem briefAlone :
    ∃ a durable : Bool → Prop,
    restoration «joshua» «yerovam-(son-of-jehoash)» a a ∧
    brief «rebbi-sidor» «rabbi-mana-(i)» a durable := by
  exact ⟨fun _ => True,fun _ => False,⟨rfl,rfl,fun _ h => h⟩,rfl,rfl,true,trivial,id⟩

def due (teacher : Person) (inbound outbound : Nat) :=
  if teacher = «rabbi-eliezer-b-hyrcanus» then inbound + outbound else inbound

theorem exportGap (i o : Nat) :
    due «rabbi-eliezer-b-hyrcanus» i o - due «rabbi-akiva» i o = o ∧
    (due «rabbi-eliezer-b-hyrcanus» i o = due «rabbi-akiva» i o ↔ o = 0) := by
  simp [due,«rabbi-akiva»,«rabbi-eliezer-b-hyrcanus»]

end Talmud.BoundaryRestoration
