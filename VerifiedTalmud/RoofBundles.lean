import VerifiedTalmud.Catalog

namespace Talmud.RoofBundles
open Catalog

/- SOURCE: Jerusalem Sukkah 1:6:1–3.
MODELING: Use the twenty-five minimum reported by Yaakov bar
Abbaya and Rav Sheshet. Other defining qualities of a bundle are
held fixed. Analyze the count barrier and the separately reported
straw test without inferring general fitness of a roof. -/

def excluded (a b : Person) (n : Nat) (tied roof : Prop) :=
  a = «rebbi-jacob-b-abbaya» ∧ b = «rav-sheshet» ∧ tied ∧ roof ∧ 25 ≤ n

theorem untying (n : Nat) (roof : Prop) :
    (excluded «rebbi-jacob-b-abbaya» «rav-sheshet» n True roof ∧
     ¬ excluded «rebbi-jacob-b-abbaya» «rav-sheshet» n False roof) ↔
      roof ∧ 25 ≤ n := by
  simp [excluded]

theorem merge (a b : Nat)
    (x : ¬ excluded «rebbi-jacob-b-abbaya» «rav-sheshet» a True True)
    (y : ¬ excluded «rebbi-jacob-b-abbaya» «rav-sheshet» b True True) :
    excluded «rebbi-jacob-b-abbaya» «rav-sheshet» (a+b) True True ↔ (25-a ≤ b ∧ a+b ≤ 48) := by
  simp [excluded] at x y ⊢
  omega

theorem twoParts (n : Nat) :
    (∃ a b, 0 < a ∧ 0 < b ∧ a+b = n ∧
      ¬ excluded «rebbi-jacob-b-abbaya» «rav-sheshet» a True True ∧
      ¬ excluded «rebbi-jacob-b-abbaya» «rav-sheshet» b True True) ↔
      2 ≤ n ∧ n ≤ 48 := by
  unfold excluded
  constructor
  · rintro ⟨a,b,h⟩
    simp at h
    omega
  · intro h
    exact ⟨min 24 (n-1),n-min 24 (n-1),by simp; omega⟩

def bundles (a b : Person) (parts : List Nat) :=
  ∀ n ∈ parts, ¬ excluded a b n True True

theorem bound (ns : List Nat)
    (h : bundles «rebbi-jacob-b-abbaya» «rav-sheshet» ns) :
    ns.sum ≤ 24*ns.length := by
  induction ns with
  | nil => simp
  | cons n ns ih =>
    simp [bundles,excluded] at h
    have k := ih (by simpa [bundles,excluded] using h.2)
    simp
    omega

theorem exactCapacity (k n : Nat) :
    (∃ ns : List Nat, ns.length = k ∧ ns.sum = n ∧
      (∀ x ∈ ns, 0 < x) ∧ bundles «rebbi-jacob-b-abbaya» «rav-sheshet» ns) ↔
    k ≤ n ∧ n ≤ 24*k := by
  induction k generalizing n with
  | zero =>
    simp [bundles,eq_comm]
  | succ k ih =>
    constructor
    · rintro ⟨ns,h,e,pos,b⟩
      cases ns with
      | nil => simp at h
      | cons x xs =>
        simp at h e pos
        have upper := bound _ b
        have bk : bundles «rebbi-jacob-b-abbaya» «rav-sheshet» xs :=
          fun i j => b i (List.mem_cons_of_mem _ j)
        have lo := (ih xs.sum).mp ⟨xs,h,rfl,pos.2,bk⟩
        simp at upper
        omega
    · intro limits
      let x := min 24 (n-k)
      have hx : 0 < x ∧ x ≤ 24 ∧ x ≤ n := by unfold x; omega
      obtain ⟨xs,len,total,pos,b⟩ := (ih (n-x)).mpr (by unfold x; omega)
      refine ⟨x::xs,by simp [len],by simp [total]; omega,?_,?_⟩
      · simpa using And.intro hx.1 pos
      · intro i hi
        rcases List.mem_cons.mp hi with e|e
        · subst i
          simp [excluded]
          omega
        · exact b i e

def straw (source : Person) (stalk food handle : Nat) :=
  source = rav ∧ food + handle < stalk

theorem handlesMatter (s f h : Nat) :
    (straw rav s f 0 ∧ ¬ straw rav s f h) ↔ f < s ∧ s ≤ f+h := by
  simp [straw]

end Talmud.RoofBundles
