import VerifiedTalmud.Catalog

namespace Talmud.PaltiOrder
open Catalog
set_option autoImplicit false

/- The two strict comparisons in the exposition, independent of
   any additional comparison between Joseph and Boaz elsewhere. -/
def exceeds (p : Person) (rank : Person → Nat) :=
  p = «rabbi-yochanan-b-napacha» ∧
    rank «joseph» < rank «palti-the-son-of-laish» ∧
    rank «boaz» < rank «palti-the-son-of-laish»

theorem extension (j b : Nat) :
    ∃ r, exceeds «rabbi-yochanan-b-napacha» r ∧
      r «joseph» = j ∧ r «boaz» = b ∧ r «palti-the-son-of-laish» = max j b + 1 := by
  have jb : «joseph» ≠ «boaz» := by decide
  have pj : «palti-the-son-of-laish» ≠ «joseph» := by decide
  have pb : «palti-the-son-of-laish» ≠ «boaz» := by decide
  refine ⟨fun x => if x = «joseph» then j else if x = «boaz» then b else max j b + 1,?_⟩
  simp [exceeds,Ne.symm jb,pj,pb]
  omega

theorem least (r : Person → Nat) (h : exceeds «rabbi-yochanan-b-napacha» r) :
    max (r «joseph») (r «boaz») + 1 ≤ r «palti-the-son-of-laish» := by
  obtain ⟨_,j,b⟩ := h
  omega

theorem unresolved :
    ∃ r s, exceeds «rabbi-yochanan-b-napacha» r ∧ exceeds «rabbi-yochanan-b-napacha» s ∧
      r «joseph» < r «boaz» ∧ s «boaz» < s «joseph» := by
  obtain ⟨r,h,a,b,_⟩ := extension 0 1
  obtain ⟨s,k,c,d,_⟩ := extension 1 0
  exact ⟨r,s,h,k,by omega⟩

end Talmud.PaltiOrder
