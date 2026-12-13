import VerifiedTalmud.Catalog

namespace Talmud.BrotherEvidence
open Catalog
set_option autoImplicit false

/-! Lack of recognition and failure of testimony have distinct
evidentiary roles. Kinship itself is symmetric. -/
def precedent (kin knows : Person → Person → Prop) (brother : Person) :=
  kin brother «joseph» ∧ knows «joseph» brother ∧ ¬knows brother «joseph»

theorem no_recognition_test (kin knows : Person → Person → Prop) (b : Person)
    (h : precedent kin knows b) :
    ¬(∀ p q, ¬knows p q → ¬kin p q) ∧
    ¬(∀ p q, knows p q → knows q p) :=
  ⟨fun k => k b «joseph» h.2.2 h.1,fun k => h.2.2 (k _ _ h.2.1)⟩

def burden (claimant : Person) (fear : Bool) : Person :=
  if fear then «mari-b-isak» else claimant

theorem reversal (c : Person) (h : c ≠ «mari-b-isak») (fear : Bool) :
    burden c fear = «mari-b-isak» ↔ fear = true := by
  cases fear <;> simp [burden,h]

/-- The answer rejects compounding silence with a false report. -/
def admissible (silent falseReport : Prop) := ¬(silent ∧ falseReport)

theorem conditional (s : Prop) :
    (∀ f, admissible s f → ¬f) ↔ s := by
  constructor
  · intro h
    exact Classical.byContradiction fun k => h True (fun x => k x.1) trivial
  · exact fun h _ k f => k ⟨h,f⟩

theorem silence_possible : admissible True False ∧ ¬ admissible True True := by
  simp [admissible]

theorem improvement (estate gain half share : Nat) (e : estate = 2*half)
    (k : estate + gain = 2*share) : 2*(share-half) = gain := by
  omega

theorem waiver (knowledge : Person → Prop) :
    (∃ waived : Person → Prop, (∀ p, waived p → knowledge p) ∧ waived «mari-b-isak») ↔
      knowledge «mari-b-isak» := by
  constructor
  · rintro ⟨w,h,k⟩
    exact h _ k
  · exact fun k => ⟨knowledge,fun _ => id,k⟩

theorem expenses (credit balance : Nat) (brother : Person)
    (h : brother ≠ «mari-b-isak») :
    ∃ share : Person → Nat,
      share «mari-b-isak» + share brother = credit + 2*balance ∧
      share «mari-b-isak» = share brother + credit := by
  refine ⟨fun p => if p = «mari-b-isak» then balance + credit else balance,?_⟩
  simp [h]
  <;> omega

end Talmud.BrotherEvidence
