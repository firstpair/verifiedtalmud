import VerifiedTalmud.Catalog

namespace Talmud.EstherVariants
open Catalog

/- SOURCE: Jerusalem Megillah 2:2:1–2,6. Two variants were heard
before Rav. The narrator leaves their individual allocation open.
MODELING: Code יהודים by false and יהודיים by true. Record only the
absence of a change in the reported episode. No general spelling
permission is inferred. The sewing statement is a sufficient test. -/

def heard (a b host : Person) (x y : Bool) :=
  a = «rebbi-isaac-b-abba-from-mehasia» ∧ b = «rav-chananel» ∧ host = rav ∧ x ≠ y

def customary (p : Person) (reading : Bool) :=
  p = «rabbi-yochanan-b-napacha» ∧ reading = false

theorem allocation (x : Bool) :
    ∃ y, heard «rebbi-isaac-b-abba-from-mehasia» «rav-chananel» rav x y ∧
      ∀ z, heard «rebbi-isaac-b-abba-from-mehasia» «rav-chananel» rav x z → z = y := by
  refine ⟨!x,?_⟩
  cases x <;> simp [heard]

theorem noAttribution :
    ¬ ∃ reading, ∀ x y, heard «rebbi-isaac-b-abba-from-mehasia» «rav-chananel» rav x y →
      x = reading := by
  rintro ⟨r,h⟩
  have a := h true false ⟨rfl,rfl,rfl,by decide⟩
  have b := h false true ⟨rfl,rfl,rfl,by decide⟩
  simp_all

theorem comparison (x y : Bool)
    (h : heard «rebbi-isaac-b-abba-from-mehasia» «rav-chananel» rav x y) :
    customary «rabbi-yochanan-b-napacha» x ↔ ¬ customary «rabbi-yochanan-b-napacha» y := by
  cases x <;> cases y <;> simp_all [heard,customary]

theorem noUniqueStandard (x y : Bool)
    (h : heard «rebbi-isaac-b-abba-from-mehasia» «rav-chananel» rav x y)
    (unchanged : Bool → Prop) (hx : unchanged x) (hy : unchanged y) :
    ∃ z, unchanged z ∧ ¬ customary «rabbi-yochanan-b-napacha» z := by
  by_cases k : customary «rabbi-yochanan-b-napacha» x
  · exact ⟨y,hy,(comparison x y h).mp k⟩
  · exact ⟨x,hx,k⟩

def sufficient (speaker : Person) (test : Nat → Prop) :=
  speaker = rav ∧ test 2 ∧ test 3

theorem sewingScope (n : Nat) :
    (∀ test, sufficient rav test → test n) ↔ n = 2 ∨ n = 3 := by
  constructor
  · intro h
    exact h (fun i => i = 2 ∨ i = 3) ⟨rfl,.inl rfl,.inr rfl⟩
  · rintro (rfl|rfl) f h
    · exact h.2.1
    · exact h.2.2

end Talmud.EstherVariants
