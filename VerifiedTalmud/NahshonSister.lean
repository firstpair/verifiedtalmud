import VerifiedTalmud.Catalog

namespace Talmud.NahshonSister
open Catalog

/- SOURCE: Bava Batra 110a:2.
MODELING: The text presupposes Nahshon’s known parentage. Restrict the sibling inference to distinct people with the same recorded father. No claim about heredity or a normative recommendation. -/

def siblings (father : Person → Person) (x y : Person) := x ≠ y ∧ father x = father y

def premise (reader : Person) (father : Person → Person) (x y parent : Person) :=
  reader = «rava» ∧ father x = parent ∧ father y = parent

theorem redundancy (f : Person → Person) :
    premise «rava» f «elisheva» «nachshon-ben-aminadav» «amminadab» ↔
    f «elisheva» = «amminadab» ∧ siblings f «elisheva» «nachshon-ben-aminadav» := by
  have ne : «elisheva» ≠ «nachshon-ben-aminadav» := by decide
  constructor
  · rintro ⟨_,a,b⟩
    exact ⟨a,ne,a.trans b.symm⟩
  · rintro ⟨a,_,e⟩
    exact ⟨rfl,a,e.symm.trans a⟩

theorem needed (f : Person → Person) (a : f «elisheva» = «amminadab») :
    siblings f «elisheva» «nachshon-ben-aminadav» ↔
      f «nachshon-ben-aminadav» = «amminadab» := by
  have h := redundancy f
  simpa [premise,a] using h.symm

theorem countermodel : ∃ f : Person → Person,
    f «elisheva» = «amminadab» ∧ ¬ siblings f «elisheva» «nachshon-ben-aminadav» := by
  let f := fun x => if x = «elisheva» then «amminadab» else «moses»
  have a : f «elisheva» = «amminadab» := by simp [f]
  refine ⟨f,a,?_⟩
  rw [needed f a]
  have ne : «nachshon-ben-aminadav» ≠ «elisheva» := by decide
  simp only [f,ne,↓reduceIte]
  decide

theorem majorityWithExceptions (other : Nat) :
    ∃ same, 2*same > same+other ∧
      (∀ n, 2*n > n+other → same ≤ n) := by
  refine ⟨other+1,by omega,?_⟩
  intro n h
  omega

end Talmud.NahshonSister
