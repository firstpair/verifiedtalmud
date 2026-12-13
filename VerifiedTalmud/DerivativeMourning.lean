import VerifiedTalmud.Catalog

namespace Talmud.DerivativeMourning
open Catalog
set_option autoImplicit false

def caseRules (p : Person) (b s q : Prop) := p=«rebbi-hanina-the-brother-of-rebbi-mana» ∧ (¬b ∧ ¬s ∧ q)

theorem distinction (b s : Prop) : ¬caseRules «rebbi-hanina-the-brother-of-rebbi-mana» b s b ∧ ¬caseRules «rebbi-hanina-the-brother-of-rebbi-mana» b s s := by
  unfold caseRules at *
  grind

theorem scope (q : Prop) : caseRules «rebbi-hanina-the-brother-of-rebbi-mana» False False q ↔ q := by
  unfold caseRules at *
  grind

end Talmud.DerivativeMourning
