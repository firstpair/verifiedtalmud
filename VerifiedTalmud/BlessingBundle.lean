import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Demai 5:2:3. Jonathan's five benedictions and Hiyya's collective one.
MODEL: repeat complete bundles independently. Also check the exact
arithmetic behind the approximate collection in paragraph 2.
-/
namespace Talmud.BlessingBundle
open Catalog

def count (teacher : Person) (bundles total : Nat) :=
  (teacher = «rabbi-yonatan» ∧ total=5*bundles) ∨
  (teacher = «rabbi-chiyya» ∧ total=bundles)

theorem recover (n x y : Nat)
    (a : count «rabbi-yonatan» n x) (b : count «rabbi-chiyya» n y) :
    x - y = 4*n ∧ (x=y ↔ n=0) := by
  simp [count,«rabbi-yonatan»,«rabbi-chiyya»] at *
  omega

theorem ambiguous (total : Nat) :
    (∃ n m, n ≠ m ∧ count «rabbi-yonatan» n total ∧ count «rabbi-chiyya» m total) ↔
      0 < total ∧ total % 5 = 0 := by
  simp [count,«rabbi-yonatan»,«rabbi-chiyya»]
  constructor
  · intro h
    grind
  · intro h
    refine ⟨total/5, ?_⟩
    grind

theorem estimate (whole first second dough : Nat)
    (a : first*50 = whole) (b : second*100 = whole - first)
    (c : dough*48 = whole - first - second) :
    80000*(first + second + dough) = 4001*whole := by
  omega

end Talmud.BlessingBundle
