import VerifiedTalmud.Catalog

/-!
SOURCE: Sukkah 41a:6. Yoḥanan ben Zakkai extends the outside practice from one day to seven in memory of the Temple.
MODEL: Count scheduled days across complete festival cycles before and after the ordinance. Ignore independent calendar exceptions.
-/
namespace Talmud.LulavExtension
open Catalog

def total (v : Person) (before after : Nat) :=
  before + (if v=«rabban-yochanan-b-zakkai» then 7 else 1)*after

theorem recover (n a b : Nat) (h : n=a+b) :
    total «rabban-yochanan-b-zakkai» a b-n=6*b ∧ (total «rabban-yochanan-b-zakkai» a b-n)/6=b := by
  simp [total]; omega

theorem range (n t : Nat) :
    (∃ a b, a+b=n ∧ total «rabban-yochanan-b-zakkai» a b=t) ↔ n≤t ∧ t≤7*n ∧ (t-n)%6=0 := by
  constructor
  · rintro ⟨a,b,h,k⟩; simp [total] at k; omega
  · intro h; exact ⟨n-(t-n)/6,(t-n)/6,by simp [total]; omega⟩

end Talmud.LulavExtension
