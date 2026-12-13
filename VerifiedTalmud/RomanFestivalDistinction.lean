import VerifiedTalmud.Catalog

/-!
SOURCE: Avodah Zarah 8b:4. Shmuel associates Kratesis with Roman accession. Rav Yosef distinguishes accessions under Cleopatra and the Greeks.
MODEL: Model the objection from two separately listed observances by distinct referents. Do not assign a specific festival to a specific event.
-/
namespace Talmud.RomanFestivalDistinction
open Catalog

def test (v : Person) (first second greek cleopatra : Nat) := v=«shmuel-(amora)» ∧ (first=greek ∨ first=cleopatra) ∨ v=«rav-yosef-b-chiyya» ∧ first≠second ∧ (second=greek ∨ second=cleopatra)

theorem criterion (a b g c : Nat) :
    test «shmuel-(amora)» a b g c ∧ test «rav-yosef-b-chiyya» a b g c ↔ g≠c ∧ ((a=g ∧ b=c) ∨ (a=c ∧ b=g)) := by
  simp [test,«shmuel-(amora)»,«rav-yosef-b-chiyya»] at * <;> grind

theorem boundary (a b g c : Nat) (h : test «shmuel-(amora)» a b g c) (k : test «rav-yosef-b-chiyya» a b g c) :
    test «shmuel-(amora)» b a g c ∧ test «rav-yosef-b-chiyya» b a g c := by
  simp [test,«shmuel-(amora)»,«rav-yosef-b-chiyya»] at * <;> grind

end Talmud.RomanFestivalDistinction
