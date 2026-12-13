import VerifiedTalmud.Catalog

namespace Talmud.ZenonSequence
open Catalog
set_option autoImplicit false

def assembly (p : Person) (b s t : Nat) := (p=«rebbi-jacob-b-sosai» ∧ b=80 ∨ p=«rebbi-yose-b-rebbu-abun» ∧ b=300) ∧ t=b+s

theorem difference (s t u v : Nat) (x : assembly «rebbi-jacob-b-sosai» 80 s t) (y : assembly «rebbi-yose-b-rebbu-abun» 300 u v) : (t=v ↔ s=u+220) := by
  have distinct : «rebbi-jacob-b-sosai» ≠ «rebbi-yose-b-rebbu-abun» := by decide
  unfold assembly at *
  grind

theorem same (s t v : Nat) (x : assembly «rebbi-jacob-b-sosai» 80 s t) (y : assembly «rebbi-yose-b-rebbu-abun» 300 s v) : t+220=v ∧ t<v := by
  have distinct : «rebbi-jacob-b-sosai» ≠ «rebbi-yose-b-rebbu-abun» := by decide
  unfold assembly at *
  grind

end Talmud.ZenonSequence
