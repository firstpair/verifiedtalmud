import VerifiedTalmud.Catalog

namespace Talmud.PilgrimageYears
open Catalog
set_option autoImplicit false

/-! Model the question to Rav as two rankings. The counts of years
are hypothetical and need not represent equal intervals. -/
def recordOf (blocked missed : Person → Nat) (p : Person) :=
  blocked p ≤ missed p

def openMisses (blocked missed : Person → Nat) (p : Person) :=
  missed p - blocked p

theorem reversal (b m : Person → Nat) (a : recordOf b m «yerovam-(son-of-nebat)»)
    (h : recordOf b m «hosea-the-son-of-elah») :
    openMisses b m «yerovam-(son-of-nebat)» < openMisses b m «hosea-the-son-of-elah» ↔
    m «yerovam-(son-of-nebat)» + b «hosea-the-son-of-elah» <
      m «hosea-the-son-of-elah» + b «yerovam-(son-of-nebat)» := by
  unfold recordOf at a h
  unfold openMisses
  omega

theorem after_removal (b m : Person → Nat) (h : b «hosea-the-son-of-elah» = 0) :
    openMisses b m «yerovam-(son-of-nebat)» < openMisses b m «hosea-the-son-of-elah» ↔
    m «yerovam-(son-of-nebat)» < m «hosea-the-son-of-elah» + b «yerovam-(son-of-nebat)» ∧
      0 < m «hosea-the-son-of-elah» := by
  unfold openMisses
  omega

theorem unequal_totals (n : Nat) :
    ∃ b m, m «yerovam-(son-of-nebat)» = m «hosea-the-son-of-elah» + n ∧
      b «yerovam-(son-of-nebat)» = m «yerovam-(son-of-nebat)» ∧
      b «hosea-the-son-of-elah» = 0 ∧
      openMisses b m «yerovam-(son-of-nebat)» < openMisses b m «hosea-the-son-of-elah» := by
  refine ⟨fun p => if p = «hosea-the-son-of-elah» then 0 else 1+n,
          fun p => if p = «hosea-the-son-of-elah» then 1 else 1+n, ?_⟩
  simp [openMisses,show «yerovam-(son-of-nebat)» ≠ «hosea-the-son-of-elah» by decide]

end Talmud.PilgrimageYears
