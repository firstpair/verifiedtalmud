import VerifiedTalmud.Catalog

namespace Talmud.ReinReports
open Catalog
set_option autoImplicit false

def testimony (p : Person) (s a w : Prop) := p=«shmuel-(amora)» ∧ ((w → a) ∧ (a → s))

theorem ordered (s a w : Prop) (h : testimony «shmuel-(amora)» s a w) : (w → s) ∧ (¬s → ¬a ∧ ¬w) := by
  unfold testimony at *
  grind

theorem missing : testimony «shmuel-(amora)» True False False ∧ testimony «shmuel-(amora)» True True False ∧ ¬testimony «shmuel-(amora)» True False True := by
  unfold testimony at *
  grind

end Talmud.ReinReports
