import VerifiedTalmud.Catalog
/-! 107b:10–11. The four figures are identified by Yoḥanan as Gehazi and three sons. Use abstract witnesses for the sons. Their personal names are not supplied. -/
namespace Talmud.GateIdentification
open Catalog

def party (p : Person) (sons group : List Person) :=
  p = «rabbi-yochanan-b-napacha» ∧ sons.length = 3 ∧ group.Perm («gechazi» :: sons) ∧ group.Nodup
theorem account (s g : List Person) (h : party «rabbi-yochanan-b-napacha» s g) : g.length = 4 ∧ «gechazi» ∈ g := by
  exact ⟨by rw [h.2.2.1.length_eq,List.length_cons,h.2.1], h.2.2.1.mem_iff.mpr (by simp)⟩
theorem otherThree (s g : List Person) (h : party «rabbi-yochanan-b-napacha» s g) (p : Person) :
    p ∈ s ↔ p ∈ g ∧ p ≠ «gechazi» := by
  have n := (h.2.2.1.nodup_iff.mp h.2.2.2)
  rw [List.nodup_cons] at n
  rw [h.2.2.1.mem_iff,List.mem_cons]
  grind
theorem sameSons (s t g : List Person) (u : party «rabbi-yochanan-b-napacha» s g) (w : party «rabbi-yochanan-b-napacha» t g) :
    s.Perm t := List.Perm.cons_inv (u.2.2.1.symm.trans w.2.2.1)

end Talmud.GateIdentification
