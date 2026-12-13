import VerifiedTalmud.Catalog

namespace Talmud.GoldCounts
open Catalog
set_option autoImplicit false

/-! Yoma 4:4:12. Temporal scope of the reported synchrony.
The direction from outside to inside is enough. No reverse
implication or historical reconstruction is assumed. -/
inductive Report where | growth | endGrowth
def source : Report → Person
  | .growth => «rebbi-aha-b-isaac»
  | .endGrowth => «rebbi-isaac-hinena-b-isaac»

def king : Report → Person
  | .growth => «king-solomon»
  | .endGrowth => «menasseh-(king-of-judah)»

def claim (r : Report) (scope outside inside : Nat → Prop) (stop : Nat) :=
  match r with
  | .growth => ∀ t, scope t → outside t → inside t
  | .endGrowth => ∀ t, stop ≤ t → ¬ inside t

theorem compatibility (s out : Nat → Prop) (k : Nat) :
    (∃ i, ∀ r, claim r s out i k) ↔ ∀ t, s t → out t → t < k := by
  constructor
  · rintro ⟨i,h⟩ t ht ho
    have grow := h .growth
    have stop := h .endGrowth
    exact Nat.lt_of_not_ge (fun n => stop t n (grow t ht ho))
  · intro h
    refine ⟨fun t => s t ∧ out t,?_⟩
    intro r
    cases r
    · exact fun _ hs ho => ⟨hs,ho⟩
    · exact fun t n x => (Nat.not_le.mpr (h t x.1 x.2)) n

theorem conflict (out : Nat → Prop) (k : Nat) (later : ∃ t, k ≤ t ∧ out t) :
    ¬ ∃ i, ∀ r, claim r (fun _ => True) out i k := by
  obtain ⟨t,h,o⟩ := later
  exact fun x => (Nat.not_le.mpr ((compatibility _ _ _).mp x t trivial o)) h

theorem until_stop (out : Nat → Prop) (k : Nat) :
    ∃ i, ∀ r, claim r (fun t => t < k) out i k :=
  (compatibility _ _ _).mpr (fun _ h _ => h)

theorem scope_sensitive (r : Report) :
    (∃ out i k, claim r (fun t => t < k) out i k ∧
       ¬claim r (fun _ => True) out i k) ↔
    source r = «rebbi-aha-b-isaac» ∧ king r = «king-solomon» := by
  cases r
  · exact iff_of_true ⟨fun _ => True,fun _ => False,0,
      fun _ h _ => False.elim (Nat.not_lt_zero _ h),
      fun h => h 0 trivial trivial⟩ ⟨rfl,rfl⟩
  · constructor
    · rintro ⟨_,_,_,h,n⟩
      exact False.elim (n h)
    · intro h
      exact False.elim ((by decide : «menasseh-(king-of-judah)» ≠ «king-solomon») h.2)

theorem excludes (r : Report) (k : Nat) :
    (∀ s o i, claim r s o i k → ¬i k) ↔
    source r = «rebbi-isaac-hinena-b-isaac» ∧ king r = «menasseh-(king-of-judah)» := by
  cases r
  · constructor
    · intro h
      exact False.elim (h (fun _ => True) (fun _ => True) (fun _ => True)
        (fun _ _ _ => trivial) trivial)
    · intro h
      exact False.elim ((by decide : «king-solomon» ≠ «menasseh-(king-of-judah)») h.2)
  · exact iff_of_true (fun _ _ _ h => h k (Nat.le_refl _)) ⟨rfl,rfl⟩

end Talmud.GoldCounts
