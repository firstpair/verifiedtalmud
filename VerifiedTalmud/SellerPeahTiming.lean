import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Peah 2:5:5. Bon bar Hiyya’s seller inference is challenged by when the field incurred liability.
MODEL: Test the proposed analogy under matching obligation status at transfer. Model strict prior liability and leave simultaneous events outside.
-/
namespace Talmud.SellerPeahTiming
open Catalog

def test (v : Person) (a s t : Nat) := v=«rebbi-abun-b-rebbi-hiyya» ∧ (((a<t) ↔ (s<t)))

theorem criterion (a s t : Nat) (q : a≤s) :
    ¬test «rebbi-abun-b-rebbi-hiyya» a s t ↔ a<t ∧ t≤s := by
  simp [test] at * <;> grind

theorem boundary (a e s t : Nat) (h : test «rebbi-abun-b-rebbi-hiyya» a e t) (q : test «rebbi-abun-b-rebbi-hiyya» e s t) :
    test «rebbi-abun-b-rebbi-hiyya» a s t := by
  simp [test] at * <;> grind

end Talmud.SellerPeahTiming
