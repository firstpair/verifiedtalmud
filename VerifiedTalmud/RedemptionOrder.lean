import VerifiedTalmud.FirstbornDues

/-! Kiddushin 29a:18–29b:7 and Bekhorot 49b:6–9.
SOURCE: the two property classes are worth five each, only an older
obligation could reach sold land. MODEL: extend this to whole sela,
combining it explicitly with the separate discussion of five firstborn
sons, each already established as liable. Count a payment once only. -/
namespace Talmud.RedemptionOrder
open Catalog

def plan (view : Option Person) (sons free sold recovered : Nat) :=
  recovered ≤ sold ∧ recovered ≤ 5 ∧
  (recovered = 0 ∨ view = some «rabbi-yehudah-b-ilai») ∧
  5*sons + (5-recovered) ≤ free

def covers (view : Option Person) (sons free sold : Nat) :=
  ∃ r, plan view sons free sold r

theorem parallel (v : Option Person) (f s : Nat) :
    covers v 1 f s ↔ FirstbornDues.both v f s := by
  simp [covers,plan,FirstbornDues.both]

theorem exact_recovery (n f s r : Nat) :
    plan (some «rabbi-yehudah-b-ilai») n f s r ↔
    5*n ≤ f ∧ 5*n+5-f ≤ r ∧ r ≤ min s 5 := by
  simp [plan]
  omega

theorem least_collection (n f s : Nat)
    (h : covers (some «rabbi-yehudah-b-ilai») n f s) :
    plan (some «rabbi-yehudah-b-ilai») n f s (5*n+5-f) ∧
    ∀ r, plan (some «rabbi-yehudah-b-ilai») n f s r → 5*n+5-f ≤ r := by
  obtain ⟨r,h⟩ := h
  rw [exact_recovery] at h
  refine ⟨(exact_recovery ..).mpr (by omega),?_⟩
  exact fun _ hr => ((exact_recovery ..).mp hr).2.1

theorem reduce_to_one (v : Option Person) (n f s : Nat) :
    covers v (n+1) f s ↔ 5*n ≤ f ∧ FirstbornDues.both v (f-5*n) s := by
  rw [← parallel]
  constructor
  · rintro ⟨r,a,b,c,d⟩
    exact ⟨by omega,r,a,b,c,by omega⟩
  · rintro ⟨h,r,a,b,c,d⟩
    exact ⟨r,a,b,c,by omega⟩

theorem differential (n f s : Nat) :
    (covers (some «rabbi-yehudah-b-ilai») (n+1) f s ∧ ¬ covers none (n+1) f s) ↔
    5*(n+1) ≤ f ∧ f < 5*(n+2) ∧ 5*(n+2) ≤ f+s := by
  rw [reduce_to_one,reduce_to_one]
  have h := FirstbornDues.collection_changes_result (f-5*n) s
  constructor
  · rintro ⟨⟨a,b⟩,c⟩
    have x := h.mp ⟨b,fun y => c ⟨a,y⟩⟩
    omega
  · intro hs
    obtain ⟨x,y⟩ := h.mpr (by omega)
    exact ⟨⟨by omega,x⟩,fun e => y e.2⟩

theorem five_sons (f : Nat) :
    covers (some «rabbi-yehudah-b-ilai») 5 f 5 ↔ 25 ≤ f := by
  rw [reduce_to_one _ 4,FirstbornDues.enough_for_both]
  omega

theorem five_alone (s : Nat) :
    plan (some «rabbi-yehudah-b-ilai») 1 5 5 s ↔ s = 5 := by
  rw [exact_recovery]
  omega

theorem freed_asset (n f s : Nat) (h : covers (some «rabbi-yehudah-b-ilai») n f (s+1)) :
    covers (some «rabbi-yehudah-b-ilai») n (f+1) s := by
  obtain ⟨r,h⟩ := h
  refine ⟨r-1,?_⟩
  rw [exact_recovery] at *
  omega

theorem false_analogy (f : Nat) :
    (covers (some «rabbi-yehudah-b-ilai») 1 f 5 ∧
      ¬ covers (some «rabbi-yehudah-b-ilai») 5 f 5) ↔ 5 ≤ f ∧ f < 25 := by
  rw [five_sons,parallel,FirstbornDues.enough_for_both]
  omega

end Talmud.RedemptionOrder
