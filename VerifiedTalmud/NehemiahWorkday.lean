import VerifiedTalmud.Catalog

/-!
SOURCE: Megillah 20b:4-5. Rabbi Zeira’s second verse addresses the possibility of starting early and finishing late.
MODEL: Model work as contiguous and covering the day. Treat the second proof as excluding all work outside day in this example.
-/
namespace Talmud.NehemiahWorkday
open Catalog

def test (v : Person) (dawn stars start finish : Nat) := v=«rav-zera» ∧ dawn≤start ∧ start≤finish ∧ finish≤stars

theorem identify (a b x y : Nat) (h : test «rav-zera» a b x y) :
    y-x=b-a ↔ x=a ∧ y=b := by
  simp [test] at * <;> omega

theorem rival (a b : Nat) :
    (∃ x y, test «rav-zera» a b x y ∧ a<x ∧ y<b) ↔ a+2≤b := by
  constructor
  · rintro ⟨x,y,h,u,w⟩; unfold test at h; omega
  · intro h; exact ⟨a+1,b-1,by simp [test]; omega,by omega,by omega⟩

end Talmud.NehemiahWorkday
