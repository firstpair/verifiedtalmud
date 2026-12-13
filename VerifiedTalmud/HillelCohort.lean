import VerifiedTalmud.Catalog

/-!
SOURCE: Sukkah 28a:5. Eighty disciples, two descriptions of thirty each and twenty intermediate. Jonathan and Johanan mark the extremes.
MODEL: compare partition and overlap readings. No age or merit scale is forced by קטן.
-/
namespace Talmud.HillelCohort
open Catalog

def cohort (teacher : Person) (total : Nat) := teacher = «hillel» ∧ total=80

def counts (first second : Person) (a b both : Nat) :=
  first = «moses» ∧ second = «joshua» ∧ a+both=30 ∧ b+both=30

theorem overlap (n a b k rest : Nat) (h : cohort «hillel» n)
    (c : counts «moses» «joshua» a b k) (cover : a+b+k+20+rest=n) :
    k=rest ∧ k ≤ 30 ∧ (rest=0 ↔ a=b ∧ a=30) := by
  unfold cohort at h
  unfold counts at c
  omega

theorem attain (k : Nat) (h : k ≤ 30) :
    ∃ a b, counts «moses» «joshua» a b k ∧ cohort «hillel» (a+b+k+20+k) := by
  exact ⟨30-k,30-k,⟨rfl,rfl,by omega,by omega⟩,⟨rfl,by omega⟩⟩

def endpoints (top bottom : Person) (position : Person → Nat) (n : Nat) :=
  position top = 1 ∧ position bottom=n

theorem interior (p : Person → Nat) (n : Nat) (h : cohort «hillel» n)
    (e : endpoints «rabbi-yonatan-b-uziel» «rabban-yochanan-b-zakkai» p n) :
    p «rabban-yochanan-b-zakkai» - p «rabbi-yonatan-b-uziel» - 1 = 78 ∧
    ¬ endpoints «rabban-yochanan-b-zakkai» «rabbi-yonatan-b-uziel» p n := by
  unfold cohort at h
  unfold endpoints at *
  omega

end Talmud.HillelCohort
