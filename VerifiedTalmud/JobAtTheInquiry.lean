import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 15a:14. Rava places Job in the generation of the spies, reading the question as asking about a protector.
MODEL: Model temporal compatibility as a common moment of Job’s life and the inquiry interval. Both endpoints inclusive. Do not claim a historical date.
-/
namespace Talmud.JobAtTheInquiry
open Catalog

def test (v : Person) (other : Person) (birth death first last : Nat) := v=«rava» ∧ other=«job-of-uz» ∧ ∃ t, birth≤t ∧ t≤death ∧ first≤t ∧ t≤last

theorem criterion (b d f l : Nat) :
    test «rava» «job-of-uz» b d f l ↔ max b f≤min d l := by
  constructor
  · rintro ⟨_,_,t,h,k,p,q⟩
    omega
  · intro h
    exact ⟨rfl,rfl,max b f,by omega⟩

theorem boundary (b d f l : Nat) (h : test «rava» «job-of-uz» b d f l) :
    test «rava» «job-of-uz» b d f f ∨ test «rava» «job-of-uz» b b f l := by
  simp only [criterion] at * <;> omega

end Talmud.JobAtTheInquiry
